import pathlib,json,hashlib,sys
root=pathlib.Path(sys.argv[1]); low,high=map(int,sys.argv[2:4])
records=[]
for i in range(low,high):
    p=(root/f'{i}.json').read_bytes(); f=(root/f'fields-{i}.json').read_bytes()
    a,b=map(json.loads,[p,f])
    assert i==a['chart']==b['chart'] and b['first']==0 and b['end']==len(a['supports'])==len(b['results'])
    assert [r['phasePolynomial'] for r in a['supports']]==[r['phasePolynomial'] for r in b['results']]
    assert [len(r['ids']) for r in a['supports']]==[r['recordCount'] for r in b['results']]
    records.append(dict(chart=i,words=a['words'],wild=a['wild'],phase_factors=a['factors'],
                       phase_supports=b['end'],field_pieces=sum(x['fields'] for x in b['results']),
                       eligible=[r for r in b['results'] if r['eligible']],phase_sha256=hashlib.sha256(p).hexdigest(),
                       fields_sha256=hashlib.sha256(f).hexdigest()))
print(json.dumps(dict(range=[low,high],records=records),separators=(',',':')))
