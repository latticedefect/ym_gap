# Fill the template with the literals of gen.sage: python3 scratch_petrie/fill.py (from ym_gap/)
import re
t = open('scratch_petrie/literals.txt').read()
blocks = {}
for m in re.finditer(r'-- (\S+(?: \d+)?)\n(.*?)\n\n', t, re.S):
    blocks[m.group(1)] = m.group(2)
s = open('scratch_petrie/PetrieRings.template.lean').read()
for k in [1,2,3,4,5,6,7,8,10,12,24]:
    s = s.replace('@@C%d@@' % k, blocks['C^%d' % k])
s = s.replace('@@G@@', blocks['G']).replace('@@S@@', blocks['S']).replace('@@FA@@', blocks['FA']).replace('@@FB@@', blocks['FB'])
rings = [blocks['ring %d' % i] for i in range(8)]
s = s.replace('@@RINGS@@', ',\n  '.join(rings))
assert '@@' not in s
open('YMGap/PetrieRings.lean', 'w').write(s)
