import json,sys
x=json.load(sys.stdin);case,=x['cases'];codes=[]
for p,kind,w in case['rows']:
    if kind!='even':codes.append(int(w)*(-1 if kind=='fermat' else 1))
print(json.dumps({'n':case['n'],'odd_codes':codes,'nodes':x['nodes']},sort_keys=True,separators=(',',':')))
