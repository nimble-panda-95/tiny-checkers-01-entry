import json, os, sys, http.client, urllib.parse

U = os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
FILES = "abcdefgh"
# squares 0..31: rank = sq>>2, file = (sq&3)*2 + (rank&1). dirs: 0:(+1,-1) 1:(+1,+1) 2:(-1,-1) 3:(-1,+1)
DR = (1, 1, -1, -1); DF = (-1, 1, -1, 1)
def rk(s): return s >> 2
def fl(s): return (s & 3) * 2 + (s >> 2 & 1)
def sqof(f, r): return r * 4 + (f >> 1)
def nm(s): return FILES[fl(s)] + str(rk(s) + 1)
# STEP[sq][d], JUMP[sq][d]: -1 off board
STEP = []; JUMP = []
for s in range(32):
    st = []; jm = []
    for d in range(4):
        r1 = rk(s) + DR[d]; f1 = fl(s) + DF[d]
        st.append(sqof(f1, r1) if 0 <= r1 < 8 and 0 <= f1 < 8 else -1)
        r2 = rk(s) + 2 * DR[d]; f2 = fl(s) + 2 * DF[d]
        jm.append(sqof(f2, r2) if 0 <= r2 < 8 and 0 <= f2 < 8 else -1)
    STEP.append(st); JUMP.append(jm)
# PST: men advance bonus + centre; kings centre bonus (black perspective)
ADV = (0, 2, 5, 9, 14, 20, 28, 0)
PM = [ADV[rk(s)] + (2 if 2 <= fl(s) <= 5 else 0) + (3 if rk(s) == 0 else 0) for s in range(32)]
PK = [max(0, 8 - abs(fl(s) - 3.5) - abs(rk(s) - 3.5)) for s in range(32)]
MANV = 100; KINGV = 175
def val_m(s, black):  # value of a man on s from its owner's perspective
    return MANV + (PM[s] if black else PM[31 - s])
def val_k(s, black):
    return KINGV + (PK[s] if black else PK[31 - s])
# Zobrist (fixed seed -> deterministic)
import random
_R = random.Random(20261201)
Z = [[_R.getrandbits(64) for _ in range(32)] for _ in range(4)]
ZSIDE = _R.getrandbits(64)
INF = 10 ** 9; MATE = 100000
NODES = [0]; CAP = 25000
TT = {}

def parse_pos(p):
    bm = bk = wm = wk = 0
    for i, c in enumerate(p.split()[0]):
        if c == 'b': bm |= 1 << i
        elif c == 'B': bk |= 1 << i
        elif c == 'w': wm |= 1 << i
        elif c == 'W': wk |= 1 << i
    side = 0 if p.split()[1] == 'b' else 1
    return bm, bk, wm, wk, side

def zhash(bm, bk, wm, wk, side):
    h = ZSIDE if side else 0
    for bb, t in ((bm, 0), (bk, 1), (wm, 2), (wk, 3)):
        while bb:
            l = bb & -bb; h ^= Z[t][l.bit_length() - 1]; bb ^= l
    return h

def caps_from(bm, bk, wm, wk, side, frm, is_king, res):
    """DFS multi-jumps from frm; appends (frm, to, caps, crown)."""
    if side == 0:
        em, ek = wm, wk; om, ok = bm, bk
    else:
        em, ek = bm, bk; om, ok = wm, wk
    enemy = em | ek
    occ = om | ok | enemy
    dirs = (0, 1, 2, 3) if is_king else ((0, 1) if side == 0 else (2, 3))
    crown_rank = 7 if side == 0 else 0
    # iterative DFS over jump chains; occ with mover at cur, captured removed
    base = occ & ~(1 << frm)
    stack = [(frm, 0)]
    while stack:
        cur, caps = stack.pop()
        occ2 = (base | (1 << cur)) & ~caps
        moved = False
        for d in dirs:
            mid = STEP[cur][d]; land = JUMP[cur][d]
            if mid < 0 or land < 0: continue
            if not (enemy >> mid) & 1: continue
            if (caps >> mid) & 1: continue
            if (occ2 >> land) & 1: continue
            if not is_king and rk(land) == crown_rank:
                res.append((frm, land, caps | (1 << mid), True)); moved = True; continue
            stack.append((land, caps | (1 << mid))); moved = True
        if not moved and caps:
            res.append((frm, cur, caps, False))

def gen_moves(bm, bk, wm, wk, side):
    """All legal moves as (frm, to, caps, crown). Captures compulsory."""
    if side == 0: om, ok, em, ek = bm, bk, wm, wk
    else: om, ok, em, ek = wm, wk, bm, bk
    res = []
    b = om
    while b:
        l = b & -b; s = l.bit_length() - 1; b ^= l
        caps_from(bm, bk, wm, wk, side, s, False, res)
    b = ok
    while b:
        l = b & -b; s = l.bit_length() - 1; b ^= l
        caps_from(bm, bk, wm, wk, side, s, True, res)
    if res: return res
    occ = om | ok | em | ek
    for pieces, king in ((om, False), (ok, True)):
        dirs = (0, 1, 2, 3) if king else ((0, 1) if side == 0 else (2, 3))
        b = pieces
        while b:
            l = b & -b; s = l.bit_length() - 1; b ^= l
            for d in dirs:
                t = STEP[s][d]
                if t >= 0 and not (occ >> t) & 1:
                    crown = (not king) and rk(t) == (7 if side == 0 else 0)
                    res.append((s, t, 0, crown))
    return res

def do_move(bm, bk, wm, wk, side, m, sc, h):
    """Apply move; return (bm,bk,wm,wk, new_score_black_perspective, new_hash)."""
    frm, to, caps, crown = m
    if side == 0:
        if (bm >> frm) & 1:
            bm &= ~(1 << frm); v_from = val_m(frm, True); h ^= Z[0][frm]
            if crown: bk |= 1 << to; v_to = val_k(to, True); h ^= Z[1][to]
            else: bm |= 1 << to; v_to = val_m(to, True); h ^= Z[0][to]
        else:
            bk &= ~(1 << frm); v_from = val_k(frm, True); h ^= Z[1][frm]
            bk |= 1 << to; v_to = val_k(to, True); h ^= Z[1][to]
        d = v_to - v_from
        c = caps
        while c:
            l = c & -c; s = l.bit_length() - 1; c ^= l
            if (wm >> s) & 1: wm &= ~l; d += val_m(s, False); h ^= Z[2][s]
            else: wk &= ~l; d += val_k(s, False); h ^= Z[3][s]
        return bm, bk, wm, wk, sc + d, h ^ ZSIDE
    else:
        if (wm >> frm) & 1:
            wm &= ~(1 << frm); v_from = val_m(frm, False); h ^= Z[2][frm]
            if crown: wk |= 1 << to; v_to = val_k(to, False); h ^= Z[3][to]
            else: wm |= 1 << to; v_to = val_m(to, False); h ^= Z[2][to]
        else:
            wk &= ~(1 << frm); v_from = val_k(frm, False); h ^= Z[3][frm]
            wk |= 1 << to; v_to = val_k(to, False); h ^= Z[3][to]
        d = v_to - v_from
        c = caps
        while c:
            l = c & -c; s = l.bit_length() - 1; c ^= l
            if (bm >> s) & 1: bm &= ~l; d += val_m(s, True); h ^= Z[0][s]
            else: bk &= ~l; d += val_k(s, True); h ^= Z[1][s]
        return bm, bk, wm, wk, sc - d, h ^ ZSIDE

def score_of(bm, bk, wm, wk):
    s = 0
    for bb, t, black in ((bm, 0, True), (bk, 1, True), (wm, 0, False), (wk, 1, False)):
        b = bb
        while b:
            l = b & -b; sq = l.bit_length() - 1; b ^= l
            s += (val_m(sq, black) if t == 0 else val_k(sq, black)) * (1 if black else -1)
    return s

def qsearch(bm, bk, wm, wk, side, sc, alpha, beta, ply):
    NODES[0] += 1
    if NODES[0] > CAP: raise TimeoutError
    stand = sc if side == 0 else -sc
    if stand >= beta: return beta
    if stand > alpha: alpha = stand
    moves = gen_moves(bm, bk, wm, wk, side)
    caps = [m for m in moves if m[2]]
    if not caps:
        if not moves: return -MATE + ply
        return alpha
    caps.sort(key=lambda m: -bin(m[2]).count("1"))
    for m in caps:
        nb = do_move(bm, bk, wm, wk, side, m, sc, 0)
        v = -qsearch(nb[0], nb[1], nb[2], nb[3], 1 - side, nb[4], -beta, -alpha, ply + 1)
        if v >= beta: return beta
        if v > alpha: alpha = v
    return alpha

def search(bm, bk, wm, wk, side, sc, h, depth, alpha, beta, ply):
    NODES[0] += 1
    if NODES[0] > CAP: raise TimeoutError
    if depth <= 0:
        return qsearch(bm, bk, wm, wk, side, sc, alpha, beta, ply)
    ent = TT.get(h)
    ttmove = None
    if ent and ent[0] >= depth:
        if ent[2] == 0: return ent[1]
        if ent[2] == 1 and ent[1] >= beta: return ent[1]
        if ent[2] == 2 and ent[1] <= alpha: return ent[1]
        ttmove = ent[3]
    moves = gen_moves(bm, bk, wm, wk, side)
    if not moves: return -MATE + ply
    if len(moves) == 1:
        m = moves[0]
        nb = do_move(bm, bk, wm, wk, side, m, sc, h)
        return -search(nb[0], nb[1], nb[2], nb[3], 1 - side, nb[4], nb[5], depth - 1, -beta, -alpha, ply + 1)
    def order(m):
        s = 0
        if ttmove and m[0] == ttmove[0] and m[1] == ttmove[1]: s += 100000
        s += bin(m[2]).count("1") * 1000
        if m[3]: s += 500
        return -s
    moves.sort(key=order)
    best = -INF; bestm = None; flag = 2
    a = alpha
    for m in moves:
        nb = do_move(bm, bk, wm, wk, side, m, sc, h)
        v = -search(nb[0], nb[1], nb[2], nb[3], 1 - side, nb[4], nb[5], depth - 1, -beta, -a, ply + 1)
        if v > best:
            best = v; bestm = m
            if v > a:
                a = v
                if a >= beta:
                    flag = 1; break
    if best > alpha: flag = 0 if best < beta else 1
    if len(TT) > 300000: TT.clear()
    TT[h] = (depth, best, flag, bestm)
    return best

def parse_env_move(mv, bm, bk, wm, wk, side):
    sqs = [mv[i:i + 2] for i in range(0, len(mv), 2)]
    def idx(nm_):
        f = FILES.index(nm_[0]); r = int(nm_[1]) - 1
        return r * 4 + (f >> 1)
    path = [idx(x) for x in sqs]
    frm, to = path[0], path[-1]
    caps = 0
    for a, b in zip(path, path[1:]):
        if abs(rk(b) - rk(a)) == 2:
            caps |= 1 << idx(FILES[(fl(a) + fl(b)) // 2] + str((rk(a) + rk(b)) // 2 + 1))
    is_man = ((bm >> frm) & 1) if side == 0 else ((wm >> frm) & 1)
    crown = bool(is_man) and rk(to) == (7 if side == 0 else 0)
    return (frm, to, caps, crown)

def choose(bm, bk, wm, wk, side, legal_strs):
    sc = score_of(bm, bk, wm, wk)
    h = zhash(bm, bk, wm, wk, side)
    moves = [parse_env_move(s, bm, bk, wm, wk, side) for s in legal_strs]
    mine = gen_moves(bm, bk, wm, wk, side)
    if set(map(tuple, mine)) != set(map(tuple, moves)):
        print(f"GEN MISMATCH side={side} pos={bm},{bk},{wm},{wk} env={sorted(moves)} mine={sorted(mine)}", file=sys.stderr)
    if len(moves) == 1:
        return legal_strs[0]
    NODES[0] = 0
    best = moves[0]; bestv = -INF
    try:
        for depth in range(1, 17):
            NODES[0] = 0
            cur_best = None; cur_v = -INF; a = -INF
            for m in moves:
                nb = do_move(bm, bk, wm, wk, side, m, sc, h)
                v = -search(nb[0], nb[1], nb[2], nb[3], 1 - side, nb[4], nb[5], depth - 1, -INF, -a, 1)
                if v > cur_v:
                    cur_v = v; cur_best = m
                    if v > a: a = v
            best = cur_best; bestv = cur_v
    except TimeoutError:
        pass
    i = moves.index(best)
    return legal_strs[i]

def post(path, body):
    global _conn
    try:
        _conn.request("POST", path, body=json.dumps(body), headers={"content-type": "application/json"})
        r = _conn.getresponse(); data = r.read()
        return json.loads(data)
    except Exception:
        _conn = http.client.HTTPConnection(urllib.parse.urlparse(U).netloc, timeout=30)
        _conn.request("POST", path, body=json.dumps(body), headers={"content-type": "application/json"})
        r = _conn.getresponse(); data = r.read()
        return json.loads(data)

_conn = http.client.HTTPConnection(urllib.parse.urlparse(U).netloc, timeout=30)

def main():
    while True:
        g = post("/game", {})
        if g.get("status") == "done":
            break
        while g.get("status") == "your_move":
            bm, bk, wm, wk, side = parse_pos(g["position"])
            mv = choose(bm, bk, wm, wk, side, g["legal_moves"])
            g = post("/move", {"game": g["game"], "move": mv})
        print(f"game {g['game']}: {g.get('outcome')} by {g.get('reason')}", file=sys.stderr)
    print(f"done: {g.get('wins')} won, {g.get('draws')} drawn, {g.get('losses')} lost", file=sys.stderr)

if __name__ == "__main__":
    main()
