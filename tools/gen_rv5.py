#!/usr/bin/env python3
"""gen_rv5.py: derive the five-step A-chain (Tower/RV5) from the six-step one (Tower/RV6).

For every source file the declarations that depend on the number of steps are selected (seed tokens, then
closure under use), rewritten by the substitution rules, and written to namespace Tower.RV5; everything else
is used from Tower.RV6 through a selective `open`.  Declarations listed in REPLACE are taken from
tools/rv5_replace/<name>.lean instead (the proofs that use the parity of the exponent).
usage: gen_rv5.py REPO_ROOT OUT_ROOT [--list]
"""
import re, sys, os, glob
REPO, OUT = sys.argv[1], sys.argv[2]
LIST = '--list' in sys.argv
HERE = os.path.dirname(os.path.abspath(__file__))
SRC6 = os.path.join(REPO, 'Tower/RV6')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|def|abbrev|instance|structure)\s+([^\s:({\[]+)', re.M)
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_'!?₀-₉]*")

def blocks(path):
    """split a file into (name or None, text) blocks; a docstring belongs to the declaration after it."""
    lines = open(path, encoding='utf-8').read().split('\n')
    starts = []
    i = 0; indoc = False
    for k, l in enumerate(lines):
        if indoc:
            if '-/' in l: indoc = False
            continue
        if l.startswith('/-!'):
            starts.append((k, 'sec')); indoc = '-/' not in l; continue
        if l.startswith('/--'):
            starts.append((k, 'doc')); indoc = '-/' not in l[3:]; continue
        if DECL.match(l): starts.append((k, 'decl'))
        elif re.match(r'^(namespace|end|open|import|section|variable|set_option)\b', l): starts.append((k, 'cmd'))
    out = []; j = 0
    while j < len(starts):
        k, kind = starts[j]
        if kind == 'doc' and j + 1 < len(starts) and starts[j + 1][1] == 'decl':
            end = starts[j + 2][0] if j + 2 < len(starts) else len(lines)
            txt = '\n'.join(lines[k:end]).rstrip('\n'); name = DECL.search(txt).group(2); out.append((name, txt)); j += 2
        elif kind == 'decl':
            end = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
            txt = '\n'.join(lines[k:end]).rstrip('\n'); name = DECL.match(lines[k]).group(2); out.append((name, txt)); j += 1
        else:
            end = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
            out.append((None, '\n'.join(lines[k:end]).rstrip('\n'))); j += 1
    return out

# all names declared in Tower.RV6 (for the selective open)
ALL6 = set()
for f in glob.glob(os.path.join(SRC6, '*.lean')):
    for m in DECL.finditer(open(f, encoding='utf-8').read()): ALL6.add(m.group(2))

SEED = re.compile(r"Fin 5|\bmu6\b|\bwalkSide\b|\bR62\b|\bmellN\b|\bmellP\b|\bRungA(1|2|2R|2N|2M|2P)?\b|besselJ0 [^\n]{0,60}?\^ 6|pow_six|\bmellM [0-9]|\bgpoly\b|\bcubeX\b|besselI0 [^\n]{0,30}?\^ 2 \* besselI1|besselI0 [^\n]{0,30}?\^ 3")
EXCLUDE = re.compile(r"^(rv6_of_\w+|mu6_eq_Lambda5|rungC_of|RungB|RungC1|RungC2|RungC|RungD|rv6_of_rungs)$")
from rv5_config import FILES, SUBS, FILE_SUBS, REPLACE, EXTRA_SEEDS, DROP, HEADERS, HAND_NAMES, EXTRA_IMPORTS

ported = set()      # names now living in Tower.RV5
plan = {}
for src, dst in FILES:
    bl = blocks(os.path.join(SRC6, src + '.lean'))
    names = [n for n, _ in bl if n]
    sel = set(n for n, t in bl if n and (SEED.search(t) or n in EXTRA_SEEDS) and not EXCLUDE.match(n) and n not in DROP)
    changed = True
    while changed:
        changed = False
        for n, t in bl:
            if n and n not in sel and not EXCLUDE.match(n) and n not in DROP:
                toks = set(ID.findall(t.split(':=', 1)[-1] if False else t))
                if toks & (sel | ported) - {n}:
                    sel.add(n); changed = True
    plan[src] = (dst, bl, sel)
    ported |= sel
if LIST:
    for src, (dst, bl, sel) in plan.items():
        print(f'{src} -> {dst}: {len(sel)} of {sum(1 for n, _ in bl if n)}:', ' '.join(n for n, _ in bl if n in sel))
    sys.exit(0)

def subst(txt, src):
    for a, b in FILE_SUBS.get(src, []) + SUBS: txt = re.sub(a, b, txt)
    return txt

done = set()
NEWNAMES = set(HAND_NAMES)
for src, (dst, bl, sel) in plan.items():
    for n in sel:
        NEWNAMES.add(subst(n, src))
        rp = os.path.join(HERE, 'rv5_replace', n + '.lean')
        if n in REPLACE:
            for m in DECL.finditer(open(rp, encoding='utf-8').read()): NEWNAMES.add(m.group(2))
CHAIN6 = set(l for l in open(os.path.join(HERE, 'rv5_chain6.txt')).read().split())
DST = {src: dst for src, dst in FILES}
IMP6 = {}; NAMES6 = {}
for m6 in CHAIN6:
    t6 = open(os.path.join(SRC6, m6 + '.lean'), encoding='utf-8').read()
    IMP6[m6] = [x for x in re.findall(r'^import Tower\.RV6\.(\w+)', t6, re.M) if x in CHAIN6]
    NAMES6[m6] = set(m.group(2) for m in DECL.finditer(t6))
NAMES6['Defs'] = {'besselI0', 'besselI1', 'besselJ0', 'besselK0', 'R62', 'mu6', 'walkSide'}
NAMES6['Ladder'] = {'RungA1', 'RungA2', 'RungA', 'rungA_of'}
def avail(src):
    seen = set(); st = [src]
    while st:
        x = st.pop()
        if x in seen: continue
        seen.add(x); st.extend(IMP6[x])
    out = set()
    for x in seen: out |= NAMES6[x]
    return out
def header(src, dst, sel_nonempty):
    txt = open(os.path.join(SRC6, src + '.lean'), encoding='utf-8').read()
    imps6 = [m for m in re.findall(r'^import Tower\.RV6\.(\w+)', txt, re.M) if m in CHAIN6]
    out = ['import Mathlib'] + ['import Tower.RV6.' + m for m in imps6] + ['import Tower.RV6.' + src, 'import Tower.RV5.Defs']
    for m in imps6:
        if m in DST and plan[m][2] and DST[m] != dst: out.append('import Tower.RV5.' + DST[m])
    for e in EXTRA_IMPORTS.get(dst, []): out.append('import ' + e)
    seen = []; [seen.append(x) for x in out if x not in seen]
    return '\n'.join(seen)
for src, (dst, bl, sel) in plan.items():
    body = []
    for n, t in bl:
        if n in sel:
            rp = os.path.join(HERE, 'rv5_replace', n + '.lean')
            if n in REPLACE: body.append(open(rp, encoding='utf-8').read().rstrip('\n'))
            else: body.append(subst(t, src))
    text = '\n\n'.join(body)
    done |= sel
    code = re.sub(r'/-.*?-/', ' ', text, flags=re.S); code = re.sub(r'--[^\n]*', ' ', code)
    toks = set(ID.findall(code))
    if not sel: continue
    opened = sorted((toks & avail(src)) - NEWNAMES)
    head = HEADERS.get(dst, {})
    doc = head.get('doc', '/-!\n# Five steps: the declarations of `Tower/RV6/%s.lean` that depend on the number of steps\n\nWritten by `tools/gen_rv5.py` from the six-step file; everything else is used from `Tower.RV6`.\n-/' % src)
    lines = [header(src, dst, True), '', doc, '', 'namespace Tower.RV5', '', 'open Real MeasureTheory', '']
    if opened:
        cur = 'open Tower.RV6 ('
        acc = []
        for o in opened:
            if len(cur) + len(o) + 1 > 100: acc.append(cur.rstrip()); cur = '  '
            cur += o + ' '
        acc.append(cur.rstrip() + ')')
        lines += acc + ['']
    lines += [head.get('pre', '')] if head.get('pre') else []
    lines += [text, '', 'end Tower.RV5', '']
    p = os.path.join(OUT, 'Tower/RV5', dst + '.lean')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, 'w', encoding='utf-8').write('\n'.join(lines))
    print('wrote', p, len(sel), 'declarations')
