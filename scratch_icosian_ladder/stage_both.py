# Stage the two wirings of 2026-11-21 (the class door at every layer, the icosian ladder) on top of HEAD in the
# shared files: HEAD + shared_edits_door.edit + shared_edits_ladder.edit, nothing of other sessions.
# Run from ym_gap/:  python3 scratch_icosian_ladder/stage_both.py
import importlib.util, subprocess
def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m); return m
door = load('door', 'scratch_icosian_tower/shared_edits_door.py')
ladder = load('ladder', 'scratch_icosian_ladder/shared_edits_ladder.py')
for path in ['YMGap.lean', 'scripts/graph.py', 'PLAN.md', 'README.md']:
    t = subprocess.run(['git', 'show', 'HEAD:ym_gap/' + path], capture_output=True, text=True, check=True).stdout
    if path in ('PLAN.md', 'README.md'):
        t = door.edit(path, t)
    t = ladder.edit(path, t)
    h = subprocess.run(['git', 'hash-object', '-w', '--stdin'], input=t, capture_output=True, text=True, check=True).stdout.strip()
    subprocess.run(['git', 'update-index', '--cacheinfo', '100644,%s,ym_gap/%s' % (h, path)], check=True)
    print(path, 'staged', h)
