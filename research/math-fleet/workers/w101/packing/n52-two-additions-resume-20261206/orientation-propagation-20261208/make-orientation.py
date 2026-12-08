from pathlib import Path
s=Path('disjoint-base.cpp').read_text();p=s.index('bool dfs(')
s=s[:p]+Path('orientation.inc').read_text()+s[p:]
s=s.replace('if(!disjointLine(b,rem))','if(!orientationLine(b,rem))')
# Do not recurse in the new wrapper.
s=s.replace('bool orientationLine(const B& b,U rem){\n if(!orientationLine(b,rem))','bool orientationLine(const B& b,U rem){\n if(!disjointLine(b,rem))')
# Make the unused old main's return explicit.
s=s.rstrip();assert s.endswith('}');s=s[:-1]+'return 0;\n}\n'
Path('orientation-base.cpp').write_text(s)
d=Path('disjoint-driver.cpp').read_text().replace('"disjoint-base.cpp"','"orientation-base.cpp"')
d=d.rstrip();assert d.endswith('}');d=d[:-1]+'cerr<<"orientation_rejects="<<orientationRejects<<" rounds="<<orientationRounds<<" forced="<<orientationForced<<"\\n";\nreturn 0;\n}\n'
Path('orientation-driver.cpp').write_text(d)
