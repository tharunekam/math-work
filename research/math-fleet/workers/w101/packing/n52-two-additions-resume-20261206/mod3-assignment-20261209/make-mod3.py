from pathlib import Path
s=Path('fused-base.cpp').read_text()
s=s.replace('bool dfs(B&b,U rem)',Path('mod3.inc').read_text()+'\n'+'bool dfs(B&b,U rem)')
s=s.replace('if(!fusedOrientationLine(b,rem))return false;','if(!fusedOrientationLine(b,rem)||!mod3Line(b,rem))return false;')
s=s.replace('if(!fusedOrientationLine(b,rem)){badline++','if(!fusedOrientationLine(b,rem)||!mod3Line(b,rem)){badline++')
Path('mod3-base.cpp').write_text(s)
s=Path('fused-driver.cpp').read_text().replace('fused-base.cpp','mod3-base.cpp').replace('return 0;\n}', 'cerr<<"mod3_checks="<<mod3Checks<<" mod3_rejects="<<mod3Reject<<"\\n";return 0;\n}')
Path('mod3-driver.cpp').write_text(s)
