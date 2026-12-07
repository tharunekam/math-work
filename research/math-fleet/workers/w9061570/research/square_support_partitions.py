"""Partition the exact square-support certificate into bounded Lean evaluations."""
from pathlib import Path
from math import prod
import hashlib
import json

CAP = 33
NODE_LIMIT = 4000
ROWS = [(3,100,9),(5,4,1),(7,100,49),(11,1000,121),(13,1000,169),
        (17,1000,289),(19,1000,361),(23,1000,529),(29,1000,841),
        (31,1000,961),(37,1,1)]
BUDGETS = [(prod(row[1] for row in ROWS[i:]),prod(row[2] for row in ROWS[i:]))
           for i in range(len(ROWS)+1)]

def options(depth,n,c):
    p=ROWS[depth][0]
    yield n,c,0
    for exponent in range(2,CAP+1,2):
        exponent_width=10 if exponent<10 else 100
        prime_width=10 if p<10 else 100
        yield n*p**exponent,(c*prime_width+p)*exponent_width+exponent,exponent


def size(depth,n,c):
    count=0
    def visit(i,number,code):
        nonlocal count
        count+=1
        if count>NODE_LIMIT:
            return
        if i==len(ROWS):
            assert number!=code,('integer fixed point',number)
            return
        numerator,denominator=BUDGETS[i]
        if (code+1)*numerator<=number*denominator:
            return
        for next_number,next_code,_ in options(i,number,code):
            visit(i+1,next_number,next_code)
            if count>NODE_LIMIT:
                return
    visit(depth,n,c)
    return count


def target(depth,n,c):
    return f'checkFactorChoices (squareTailRows.drop {depth}) {n} {c}=true'


def main():
    nodes=[]
    def write(depth,n,c):
        measured=size(depth,n,c)
        if measured==1:
            return dict(module=None,declaration=None,depth=depth,number=n,code=c,
                        measured_nodes=1,children=[])
        children=[]
        if measured>NODE_LIMIT:
            children=[write(depth+1,nn,cc) for nn,cc,_ in options(depth,n,c)]
        identifier=len(nodes)
        module=f'SquareSupportB{identifier:03d}'
        declaration=f'square_branch_{identifier:03d}'
        imports=['SquareSupportRows']+[child['module'] for child in children if child['module']]
        text='prelude\n'+''.join('import '+name+'\n' for name in imports)
        text+='\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\nnamespace OeisA67599Research\n\n'
        text+=f'theorem {declaration} :\n    {target(depth,n,c)} := by\n'
        if children:
            text+='  apply check_factor_choices_cons\n'
            conjunction='true'
            for child in reversed(children):
                branch=target(child['depth'],child['number'],child['code']).removesuffix('=true')
                conjunction=f'({branch} && {conjunction})'
            text+='  change '+conjunction+'=true\n'
            text+='  simp only ['+', '.join(child['declaration'] for child in children if child['module'])+', Bool.true_and]\n'
        else:
            text+='  decide +kernel\n'
        text+='\nend OeisA67599Research\n'
        Path(module+'.lean').write_text(text)
        row=dict(module=module,declaration=declaration,depth=depth,number=n,code=c,
                 measured_nodes=measured,children=[child['module'] for child in children if child['module']],
                 source_sha256=hashlib.sha256(text.encode()).hexdigest())
        nodes.append(row)
        return row
    roots=[]
    for exponent in range(2,34,2):
        code=2*(10 if exponent<10 else 100)+exponent
        node=write(0,2**exponent,code)
        roots.append(dict(exponent=exponent,**node))
    report=dict(exponent_cap=CAP,node_limit=NODE_LIMIT,
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                roots=roots,nodes=nodes)
    Path('square-support-partition-plan.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(nodes=len(nodes),leaves=sum(not x['children'] for x in nodes),
                         files_bytes=sum(Path(x['module']+'.lean').stat().st_size for x in nodes),
                         largest_leaf=max(x['measured_nodes'] for x in nodes if not x['children']),
                         first=nodes[0]['module'])))


if __name__=='__main__':
    main()
