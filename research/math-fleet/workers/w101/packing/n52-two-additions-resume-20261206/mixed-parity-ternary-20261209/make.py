from pathlib import Path
base=Path('old/fused-base.cpp').read_text()
base=base.replace('bool dfs(B&b,U rem)',Path('mixed23.inc').read_text()+'\nbool dfs(B&b,U rem)')
assert base.count('if(!fusedOrientationLine(b,rem))return false;')==1
base=base.replace('if(!fusedOrientationLine(b,rem))return false;','if(!fusedOrientationLine(b,rem))return false;if(!mixed23Line(b,rem))return false;')
assert base.count('if(!fusedOrientationLine(b,rem)){badline++;return;}')==1
base=base.replace('if(!fusedOrientationLine(b,rem)){badline++;return;}','if(!fusedOrientationLine(b,rem)||!mixed23Line(b,rem)){badline++;return;}')
Path('mixed23-base.cpp').write_text(base)
d=Path('old/fused-driver.cpp').read_text().replace('fused-base.cpp','mixed23-base.cpp')
d=d.replace('return 0;\n}', 'cerr<<"mixed23_checks="<<checks23<<" mixed23_rejects="<<reject23<<"\\n";return 0;\n}')
Path('mixed23-driver.cpp').write_text(d)
