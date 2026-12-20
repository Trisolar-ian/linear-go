"""Rediscover a six-point K3 win and emit a Lean certificate.
Run from the project root with Python 3.10+. Lean checks the moves,
all White replies, and the complete board histories independently.
"""
from functools import lru_cache
from pathlib import Path

def groups(s):
    i = 0
    while i < len(s):
        j = i + 1
        while j < len(s) and s[i] == s[j]:
            j += 1
        if s[i] != '.':
            yield (s[i], i, j, [v for v in (i - 1, j) if 0 <= v < len(s) and s[v] == '.'])
        i = j

def valid(s):
    return all((a for c, i, j, a in groups(s)))

def play(s, i, c):
    if i is None:
        return s
    if s[i] != '.':
        return None
    t = s[:i] + c + s[i + 1:]
    for color, l, r, a in groups(t):
        if color != c and (not a):
            t = t[:l] + '.' * (r - l) + t[r:]
    return t if valid(t) else None

def score(s):
    d = s.count('X') - s.count('O')
    for i, x in enumerate(s):
        if x == '.':
            l = s[:i].rstrip('.')[-1:]
            r = s[i + 1:].lstrip('.')[:1]
            d += int(set(l + r) == {'X'}) - int(set(l + r) == {'O'})
    return d

@lru_cache(None)
def moves(s, c):
    l = [(i, t) for i in range(6) if (t := play(s, i, c))]
    return sorted(l, key=lambda a: -(1 if c == 'X' else -1) * score(a[1])) + [(None, s)]
cnt = 0

def rec(h, c, prev, d):
    global cnt
    cnt += 1
    if d == 0:
        return None
    s = h[0]
    if c == 'X' and prev and (score(s) > 0):
        return [(None, s, [])]
    out = []
    for i, t in moves(s, c):
        if i is not None and t in h[:3]:
            continue
        if i == None and prev:
            r = [] if score(s) > 0 else None
        elif i != None and t in h:
            r = None
        else:
            r = rec([t] + h, 'O' if c == 'X' else 'X', i is None, d - 1)
        if c == 'X':
            if r != None:
                return [(i, t, r)]
        else:
            if r == None:
                return None
            out.append((i, t, r))
    return out if c == 'O' else None
for d in range(7, 18, 2):
    tree = rec(['......'], 'X', False, d)
    print(d, cnt, tree != None, flush=True)
    if tree:
        break
assert tree is not None

def num(tr):
    return sum((1 + num(r) for i, t, r in tr))
print(num(tree))

def lean(s):
    return '[' + ','.join(({'X': 'B', 'O': 'W', '.': 'E'}[x] for x in s)) + ']'

def ls(lst):
    return '[' + ','.join(map(lean, lst)) + ']'
proofs = []

def emit(tr, h, prev):
    i, t, r = tr[0]
    s = h[0]
    if i == None and prev:
        return 'Force.stop (by decide)'
    data = []
    for j, u, q in r:
        a = emit(q, [u, t] + h, j == None)
        if j == None:
            ps = a
        else:
            data.append((j, u, a))
    data.sort()
    name = 'node' + str(len(proofs))
    line = 'private theorem ' + name + ' : Force 3 ' + ls(h) + ' ' + lean(s) + ' ' + str(prev).lower() + ' := by\n'
    if i == None:
        line += '  apply pass3 (by decide)\n'
    else:
        line += '  apply play3 (z := ' + lean(t) + ') ⟨' + lean(s[:i][::-1]) + ',' + lean(s[i + 1:]) + ',rfl,rfl,rfl⟩ (by decide) (' + ps + ')\n'
    line += '  rw [show replies ' + lean(t) + ' ' + ls([t] + h) + ' = ' + ls([v for _, v, _ in data]) + ' by decide]\n'
    if len(data) == 0:
        line += '  simp\n'
    else:
        line += '  intro x hx\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx\n  rcases hx with ' + '|'.join(('rfl' for _ in data)) + '\n'
        for _, u, a in data:
            line += '  · exact ⟨by decide,' + a + '⟩\n'
    proofs.append(line)
    return name
name = emit(tree, ['......'], False)
Path('LinearGo/SixProof.lean').write_text('import LinearGo.Six\nnamespace LinearGo\nopen Cell\nset_option maxRecDepth 8000\nset_option maxHeartbeats 2000000\n\n' + '\n'.join(proofs) + '\ntheorem sixBlack : Force 3 [blank 6] (blank 6) false := ' + name + '\nend LinearGo\n')
