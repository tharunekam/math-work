function boseWitness(t) {
  if(t<1||!Number.isInteger(t))throw Error('expected a positive integer')
  const q=2*t+1,m=3*q+1,r=m-3,infinity=m-1
  const v=(x,i)=>3*x+i
  const blocks=new Set(),multiplicity=Array.from({length:m},()=>new Uint16Array(m))
  function add(a,b,c){const [i,j,k]=[a,b,c].sort((x,y)=>x-y),code=(i*m+j)*m+k
    if(i===j||j===k||i<0||k>=m||blocks.has(code))throw Error('invalid or repeated triple')
    blocks.add(code);multiplicity[i][j]++;multiplicity[i][k]++;multiplicity[j][k]++
  }
  for(let x=0;x<q;x++)add(v(x,0),v(x,1),v(x,2))
  for(let x=0;x<q;x++)for(let y=x+1;y<q;y++){
    const mid=((x+y)*(t+1))%q
    for(let i=0;i<3;i++)add(v(x,i),v(y,i),v(mid,(i+1)%3))
  }
  for(let i=0;i<infinity;i++)for(let j=i+1;j<infinity;j++)if(multiplicity[i][j]!==1)throw Error('Steiner base pair')
  add(infinity,0,1);add(infinity,0,2)
  for(let j=3;j<infinity;j+=2)add(infinity,j,j+1)
  let total=0,D=0,doubled=0
  const rowExcess=new Uint16Array(m)
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){
    const d=multiplicity[i][j]-1;if(d<0||d>1)throw Error('pair coverage')
    rowExcess[i]+=d;rowExcess[j]+=d;D+=d;doubled+=d>0;total+=d*(r+1-d)
  }
  if(D!==m/2+1||total!==r*(m+2)/2||rowExcess[0]!==3||rowExcess.slice(1).some(x=>x!==1))throw Error('global equality')
  const out={r,vertices:m,missing_complementary_triples:blocks.size,excess_pairs:doubled,score:total,minimum:r*(m+2)/2}
  if(t===1)out.blocks=[...blocks].map(k=>[Math.floor(k/(m*m)),Math.floor(k/m)%m,k%m])
  return out
}
function verifyTight(){return Array.from({length:25},(_,i)=>boseWitness(i+1))}

console.log(JSON.stringify(verifyTight(),null,2));
