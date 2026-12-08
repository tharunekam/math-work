from pathlib import Path
s=Path('orientation-base.cpp').read_text();p=s.index('bool dfs(');s=s[:p]+Path('fused-orientation.inc').read_text()+s[p:].replace('if(!orientationLine(b,rem))','if(!fusedOrientationLine(b,rem))')
Path('fused-base.cpp').write_text(s)
Path('fused-driver.cpp').write_text(Path('orientation-driver.cpp').read_text().replace('"orientation-base.cpp"','"fused-base.cpp"'))
