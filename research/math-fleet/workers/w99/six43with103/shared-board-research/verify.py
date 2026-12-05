from pathlib import Path
b=Path(__file__).resolve().parent.parent
scope={'__file__':str(b/'verify_guided.py')}
s=(b/'verify_guided.py').read_text().rsplit('exec(compile(',1)[0]
exec(compile(s,scope['__file__'],'exec'),scope)
code=scope['s'].replace("source=next((b/'candidate')","source=next((b/'shared/candidate')").replace("(b/'guided-replay.json')","(b/'shared/replay.json')")
code=code.replace("    board(arrange(idx,cutdefs[group]),cutdefs[group])","""    ids=[[],[]]
    def walk(i):
        o=data[i][3];ids[int(len(set(o))!=len(o))].append(i)
        for c in kids[i]:
            if key_of[c] not in cutdefs[group]:walk(c)
    walk(idx)
    for category in ids:
        for begin in range(0,len(category),240):board(category[begin:begin+240],cutdefs[group])""")
exec(compile(code,'validated_shared_board_replay.py','exec'),scope)
