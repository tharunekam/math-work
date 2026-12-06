import {pathToFileURL} from 'node:url';
import {integerSquareRoot,runPrimitiveSearch} from './verify.mjs';
import {extendModels} from './common-group-extension.mjs';

function gcdNumber(a,b){while(b)[a,b]=[b,a%b];return a;}
function mixPrime(x){x^=x>>>16;x=Math.imul(x,0x85ebca6b);x^=x>>>13;x=Math.imul(x,0xc2b2ae35);return (x^(x>>>16))>>>0;}
function progression(input,limit) {
  const bound=1+input*limit;
  if(!Number.isSafeInteger(bound)||bound>=4294967296)throw Error('Progression outside uint32');
  const remaining=new Uint32Array(limit+1),first=new Uint32Array(limit+1),second=new Uint32Array(limit+1);
  for(let a=1;a<=limit;a++)remaining[a]=1+input*a;
  const root=Math.floor(Math.sqrt(bound)),composite=new Uint8Array(root+1);
  for(let p=2;p<=root;p++){
    if(composite[p])continue;
    for(let j=p*p;j<=root;j+=p)composite[j]=1;
    if(input%p===0)continue;
    let f=input%p,h=p,x=1,y=0;
    while(h){const q=Math.floor(f/h);[f,h]=[h,f-q*h];[x,y]=[y,x-q*y];}
    const start=(((-x)%p)+p)%p,one=mixPrime(p^0x9e3779b9),two=mixPrime(p^0x7f4a7c15);
    for(let a=start||p;a<=limit;a+=p){
      let n=remaining[a],odd=false;
      while(n%p===0){n/=p;odd=!odd;}
      remaining[a]=n;if(odd){first[a]^=one;second[a]^=two;}
    }
  }
  for(let a=1;a<=limit;a++)if(remaining[a]>1){
    first[a]^=mixPrime(remaining[a]^0x9e3779b9);second[a]^=mixPrime(remaining[a]^0x7f4a7c15);
  }
  return {first,second};
}
function boundedTriples(u,v,C,firstMin,firstMax,primitiveMin,progressions){
  const uh=progressions.get(u).first,vh=progressions.get(v).second;
  const signatures=new Uint32Array(C+1),next=new Uint32Array(C+1),triples=[];
  let size=1;while(size<2*C)size*=2;
  const keys=new Uint32Array(size),heads=new Uint32Array(size),mask=size-1;
  for(let a=1;a<=C;a++){
    const h=(uh[a]^vh[a])>>>0;signatures[a]=h;
    let slot=h&mask;while(heads[slot]&&keys[slot]!==h)slot=(slot+1)&mask;
    keys[slot]=h;next[a]=heads[slot];heads[slot]=a;
  }
  let hashCandidates=0;
  for(let a=firstMin;a<=Math.min(firstMax,C-2);a++){
    const h=signatures[a],Au=BigInt(1+a*u),Av=BigInt(1+a*v);
    for(let b=a+1;b<C;b++){
      const target=(h^signatures[b])>>>0;let slot=target&mask;
      while(heads[slot]&&keys[slot]!==target)slot=(slot+1)&mask;
      for(let c=heads[slot];c>b;c=next[c]){
        hashCandidates++;
        if(a/gcdNumber(gcdNumber(a,b),c)<primitiveMin)continue;
        let n=Au*BigInt(1+b*u)*BigInt(1+c*u);
        if(integerSquareRoot(n)**2n!==n)continue;
        n=Av*BigInt(1+b*v)*BigInt(1+c*v);
        if(integerSquareRoot(n)**2n===n)triples.push([a,b,c]);
      }
    }
  }
  triples.sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
  return {hashCandidates,triples};
}
export function boxSearch(mode) {
  const old=Array.from({length:12},(_,i)=>i+1),fresh=[16,18,19,22,23,25,26,27,28,30,31,32];
  const boxes={
    small:{C:8192,first:[1,8190],primitive:1,us:old,vs:old,triangular:true},
    disjoint:{C:100000,first:[37,512],primitive:37,us:fresh,vs:fresh,triangular:true},
    million:{C:1000000,first:[1,24],primitive:1,us:[1,2,3,4,5,8,11,15],vs:fresh,triangular:false}
  };
  const box=boxes[mode];if(!box)throw Error('Expected small, disjoint or million');
  const progressions=new Map(box.us.map(u=>[u,progression(u,box.C)])),models=new Map,rows=[];
  for(const v of box.vs){
    if(!progressions.has(v))progressions.set(v,progression(v,box.C));
    for(const u of box.us){
      if(box.triangular&&u>=v)continue;
      const {hashCandidates,triples}=boundedTriples(u,v,box.C,...box.first,box.primitive,progressions);
      const cs=[...new Set(triples.flat())].sort((x,y)=>x-y),indices=new Map(cs.map((x,i)=>[x,i]));
      const scan=triples.length?runPrimitiveSearch(cs.map(BigInt),5000,[BigInt(u),BigInt(v)],triples.map(r=>r.map(k=>indices.get(k)))):
        {tested_noncontrol_triples:0,exact_candidate_count:0,additional_positive_inputs:[]};
      for(const [a,b,c] of triples){
        const g=gcdNumber(gcdNumber(a,b),c),key=[a/g,b/g,c/g].join(',');
        if(!models.has(key))models.set(key,new Set);
        models.get(key).add(String(u*g));models.get(key).add(String(v*g));
      }
      for(const hit of scan.additional_positive_inputs)models.get(hit.coefficients.join()).add(String(hit.input));
      rows.push({u,v,hashCandidates,triples,noncontrol:scan.tested_noncontrol_triples,
        survivors:scan.exact_candidate_count,extras:scan.additional_positive_inputs.map(t=>[t.coefficients,t.input,t.floor_square_root])});
    }
    if(!box.triangular)progressions.delete(v);
  }
  return {models,rows,box};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const mode=process.argv[2]??'small';
  const {models,rows,box}=boxSearch(mode),result=extendModels(models);
  delete result.promoted;
  const raw=rows.reduce((s,r)=>s+r.triples.length,0),noncontrol=rows.reduce((s,r)=>s+r.noncontrol,0);
  if(mode==='small'&&(raw!==3892||noncontrol!==19452216||models.size!==3449))throw Error('Small box changed');
  if(mode==='disjoint'&&(raw!==73||noncontrol!==364854||models.size!==73))throw Error('Disjoint box changed');
  console.log(JSON.stringify({mode,box,raw,noncontrol,result,rows}));
}
