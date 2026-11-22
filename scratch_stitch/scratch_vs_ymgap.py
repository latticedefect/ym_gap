"""scratch_stitch/scratch_vs_ymgap.py — for every .lean file under scratch_*/, the theorems and lemmas whose names do
not occur as a theorem, lemma or def in any file of YMGap/. Run from the ym_gap folder:

    /usr/bin/python3 scratch_stitch/scratch_vs_ymgap.py

A file with nothing missing is a working copy of a module already in YMGap/; a file with names missing holds work
that is not in YMGap/ under those names. Files with `sorry` are marked."""
import pathlib, re

R = pathlib.Path(__file__).resolve().parent.parent
names = set()
for p in (R / 'YMGap').glob('*.lean'):
    names |= set(re.findall(r'^(?:theorem|lemma|def|noncomputable def|abbrev) (\S+)', p.read_text(errors='ignore'), re.M))
total = 0
for p in sorted(R.glob('scratch_*/**/*.lean')):
    s = p.read_text(errors='ignore')
    thms = re.findall(r'^(?:theorem|lemma) (\S+)', s, re.M)
    if not thms:
        continue
    miss = [n for n in thms if n not in names]
    has_sorry = bool(re.search(r'\bsorry\b', re.sub(r'--.*', '', s)))
    if miss:
        total += 1
        print(f'{p.relative_to(R)}: {len(miss)}/{len(thms)} not in YMGap/{"  (has sorry)" if has_sorry else ""}')
        print('    ' + ', '.join(miss[:12]) + (' …' if len(miss) > 12 else ''))
print(f'\nfiles with theorems not in YMGap/: {total}')
