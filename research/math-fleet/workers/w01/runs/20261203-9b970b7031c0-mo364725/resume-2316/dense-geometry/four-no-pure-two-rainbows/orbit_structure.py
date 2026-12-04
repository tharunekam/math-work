from two_rainbow_scout import *
r=json.load(open('stage1.json'));U=list(map(tuple,r['ts'][0]));ix={v:i for i,v in enumerate(U)}
def formmaps():
 maps=[]
 for p in permutations(range(4)):
  for ss in product((-1,1),repeat=3):
   sign=(1,)+ss
   maps.append([ix[norm(tuple(s*v[j]for s,j in zip(sign,p)))[0]]for v in U])
 return maps
maps=formmaps()
# Byte tables for mask transformations
tables=[]
for mapping in maps:
 chunks=[]
 for start in range(0,48,8):
  v=[0]*256
  for a in range(1,256):
   b=a&-a;v[a]=v[a-b]|(1<<mapping[start+b.bit_length()-1])
  chunks.append(v)
 tables.append(chunks)
def canonical(m):
 bs=m.to_bytes(6,'little')
 return min(t[0][bs[0]]|t[1][bs[1]]|t[2][bs[2]]|t[3][bs[3]]|t[4][bs[4]]|t[5][bs[5]]for t in tables)
def display(m):return [v for i,v in enumerate(U) if m>>i&1]
def classify():
 sets={canonical(int(x))for x in open('raw-lifts.txt')}
 print('orbits',len(sets),'sizes',Counter(m.bit_count()for m in sets))
 cats=Counter();props=Counter()
 for m in sets:
  S=display(m);gm=[v for v in S if sum(bool(t)for t in v)==2 and max(map(abs,v))==2]
  rain=[v for v in S if sum(bool(t)for t in v)==3]
  monos=[v for v in S if max(map(abs,v))==3]
  arc=Counter((next(i for i,t in enumerate(v)if abs(t)==1),next(i for i,t in enumerate(v)if abs(t)==2))for v in gm)
  cats[len(gm),len({tuple(i for i,x in enumerate(v)if x)for v in rain}),len(monos)]+=1
  props[any(x==2 and arc.get((b,a))==2 for(a,b),x in arc.items()),bool(monos)]+=1
 print(cats,props);print([display(m)for m in sorted(sets,key=int.bit_count)[:3]])
 open('orbit-reps.json','w').write(json.dumps(sorted(sets)))
if __name__=='__main__':classify()
