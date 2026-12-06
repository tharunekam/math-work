'use strict';

function witnessCounts(p,w) {
  const mod = n => ((n%p)+p)%p;
  const curve = Array.from({length:p},(_,i)=>[i,i*i%p,i*i*i%p]);
  const key = (a,b,c) => (mod(a)*p+mod(b))*p+mod(c);
  const triples = new Int32Array(p**3);
  for (let a=0;a<p;a++) for(let b=a;b<p;b++) for(let c=b;c<p;c++) {
    const i=key(...curve[a].map((n,j)=>n+curve[b][j]+curve[c][j]));
    if(triples[i])throw Error('full curve failed B3');
    triples[i]=1+(a*p+b)*p+c;
  }
  if(curve.some(x=>x.every((v,j)=>v===w[j])))throw Error('expected an outsider');
  const pos=Array(p).fill(0),neg=Array(p).fill(0),co=new Uint8Array(p*p);
  let proper=0,simple=0,highest=0;const edges=[];
  for(let b=0;b<p;b++)for(let c=b;c<p;c++){
    let packed=triples[key(...w.map((v,j)=>v+curve[b][j]+curve[c][j]))]-1;
    if(packed<0)continue;
    const z=packed%p;packed=Math.floor(packed/p);
    const y=packed%p,x=Math.floor(packed/p);
    if([x,y,z].includes(b)||[x,y,z].includes(c))continue;
    proper++;
    if(b===c||x===y||y===z)continue;
    simple++;[x,y,z].forEach(v=>pos[v]++);neg[b]++;neg[c]++;
    const h=[x,y,z,b,c].sort((a,b)=>a-b);edges.push(h.join(','));
    for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){let k=h[i]*p+h[j];highest=Math.max(highest,++co[k]);}
  }
  if(highest>4 || new Set(edges).size!==simple)throw Error('oriented support or codegree bound failed');
  if(12*proper<(p-3)*(p-7-2*Math.sqrt(p)))throw Error('lower witness capacity');
  const omitted=curve.map(x=>key(...x.map((v,j)=>w[j]-v)));
  const secants=new Set;for(const a of curve)for(const b of curve)secants.add(key(...a.map((v,j)=>v-b[j])));
  const badPos=omitted.map((d,i)=>(d<p||secants.has(d))?i:-1).filter(i=>i>=0);
  const E=mod(w[0]**3-3*w[0]*w[1]+2*w[2]),D=mod(3*(w[0]**2-w[1]));
  const badNeg=curve.map((_,i)=>mod(E+D*i)===0?i:-1).filter(i=>i>=0);
  const bounds=(v,exception)=>{const a=v.filter((_,i)=>!exception.includes(i));return [Math.min(...a),Math.max(...a)]};
  return {p,outsider:w,proper_witnesses:proper,simple_witnesses:simple,max_codegree:highest,
    exceptional_positive_sites:badPos,exceptional_negative_sites:badNeg,
    regular_positive_range:bounds(pos,badPos),regular_negative_range:bounds(neg,badNeg)};
}
function run(){
 const out=[];
 for(const p of [17,23,31,47,61,97])for(const w of [[0,0,1],[0,1,0],[1,2,3]])out.push(witnessCounts(p,w));
 return out;
}
if(typeof module!=='undefined' && require.main===module)console.log(JSON.stringify(run(),null,2));
