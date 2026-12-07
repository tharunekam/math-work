import {factorEngine} from '../origin-catalog/origin-catalog.mjs';

function splitSelmer(P,Q,engine) {
 const p=BigInt(P),q=BigInt(Q),roots=[0n,p,q],places=new Set([2n]);
 const factor=engine.factor;
 for(const v of [p,q,q-p])for(const[k]of factor(v))places.add(k);
 const primes=[...places].sort((a,b)=>a<b?-1:1),units=[-1n,...primes],n=units.length,global=[],cert=[],tors=[[p*q,-p],[p,p*(p-q)],[q,q-p]];
 function mod(x,m){x%=m;return x<0n?x+m:x;}
 function pow(a,k,m){a=mod(a,m);let v=1n;while(k){if(k%2n)v=v*a%m;a=a*a%m;k/=2n;}return v;}
 function push(basis,m){let u=m;while(u){const j=u.toString(2).length-1;if(!basis[j]){basis[j]=u;return true;}u^=basis[j];}return false;}
 function count(b){return b.filter(x=>x!==undefined).length;}
 for(const l of [0n,...primes]){
  const dim=l===0n?1:l===2n?3:2,max=l===0n?1:l===2n?3:2,local=[],witness=[],cache=new Map;
  function sign(x){if(!x)throw Error('zero loc');if(l===0n)return x<0n?1:0;let t=0;while(x%l===0n){x/=l;t^=1;}if(l===2n){const r=Number(mod(x,8n));return t+2*([0,0,0,3,0,2,0,1][r]);}const u=mod(x,l);let s=cache.get(u);if(s===undefined){s=pow(u,(l-1n)/2n,l)===1n?0:2;cache.set(u,s);}return t+s;}
  function insert(u,v,mark){if(push(local,BigInt(sign(u)+(sign(v)<<dim))))witness.push(mark);}
  for(let i=0;i<tors.length;i++)insert(...tors[i],['T',i]);if(l!==0n&&count(local)<max){
   search:for(let dPow=0;dPow<=2;dPow++){const d=l**BigInt(dPow);for(let e=0;e<=28;e++){const z=l**BigInt(e);for(let center=0;center<3;center++)for(let t=1;t<=50;t++)for(const s of [-1n,1n]){const x=roots[center]*d*d+s*BigInt(t)*z,ns=roots.map(r=>x-r*d*d);if(ns.some(u=>!u))continue;if((sign(ns[0])^sign(ns[1])^sign(ns[2]))!==0)continue;insert(ns[0],ns[1],[String(x),String(d)]);if(count(local)===max)break search;}}}
  }if(count(local)!==max)throw Error('local image '+l);
  const maps=units.map(sign);const ls=local.filter(x=>x!==undefined).map(Number);
  function par(x){let d=0;while(x){x&=x-1;d^=1;}return d;}
  for(let w=1;w<(1<<(2*dim));w++){if(ls.some(v=>par(w&v)))continue;let row=0n;for(let j=0;j<n;j++){if(par(w&maps[j]))row|=1n<<BigInt(j);if(par(w&(maps[j]<<dim)))row|=1n<<BigInt(j+n);}push(global,row);}
  cert.push({p:String(l),witness});
 }
 return {p:String(p),q:String(q),support:primes.map(String),constraints:count(global),rankUpper:2*n-count(global)-2,global:global.filter(v=>v!==undefined).map(String),localWitnesses:cert};
}





function squareRoot(n) {
  if(n<0n)throw Error('negative square root');
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)>>1n;if(b>=a)return a;a=b;}
}
function modPow(a,k,p) {
  let y=1n; a=(a%p+p)%p;
  for(;k;k>>=1n,a=a*a%p)if(k&1n)y=y*a%p;
  return y;
}
function localClass(a,p) {
  if(!a)throw Error('zero class');
  let v=0;while(a%p===0n){a/=p;v^=1;}
  if(p===2n){const k=Number((a%8n+8n)%8n);return v|([3,7].includes(k)?2:0)|([3,5].includes(k)?4:0);}
  return v|(modPow(a,(p-1n)/2n,p)===1n?0:2);
}
function span(values) {const group=new Set([0]);for(const v of values)for(const y of [...group])group.add(v^y);return group;}
function parity(a) {let v=0;while(a){v^=1;a&=a-1;}return v;}
function reduceRows(rows) {
  const pivots=new Map();
  for(let x of rows){while(x){const i=x.toString(2).length-1;const y=pivots.get(i);if(!y){pivots.set(i,x);break;} x^=y;}}
  return [...pivots.entries()].sort((a,b)=>b[0]-a[0]).map(a=>a[1]);
}
function coordinates(n,d,roots) {
  const values=roots.map(e=>n-e*d*d);
  const i=values.indexOf(0n);
  if(i>=0)values[i]=values.filter(x=>x).reduce((a,b)=>a*b,1n);
  return values;
}
function globalClass(n,d,roots,labels) {
  function mask(z) {
    let a=z<0n?-z:z, m=z<0n?1:0;
    for(let i=1;i<labels.length;i++){let p=labels[i];while(a%p===0n){a/=p;m^=1<<i;}}
    if(squareRoot(a)**2n!==a)throw Error('Unexpected global square factor '+a);
    return m;
  }
  const [a,b]=coordinates(n,d,roots);
  return mask(a)|(mask(b)<<labels.length);
}
function selmer(cfg) {
  const roots=[0n,BigInt(cfg.p),BigInt(cfg.q)],primes=cfg.primes.map(BigInt),labels=[-1n,...primes];
  const n=labels.length, rows=[1n], local=[];
  
  for(const p of primes) {
    const bits=p===2n?3:2,size=p===2n?8:4;
    let image=new Set([0]);const witnesses=[];
    function tryAbscissa(a,d) {
      const xs=coordinates(a,d,roots).map(x=>localClass(x,p));
      if((xs[0]^xs[1]^xs[2])!==0)return;
      const pair=xs[0]|(xs[1]<<bits);
      if(!image.has(pair)){image=span([...image,pair]);witnesses.push([String(a),String(d),pair]);}
    }
    for(const r of roots)tryAbscissa(r,1n);
    for(let h=0,pk=1n;h<=24&&image.size<size;h++,pk*=p)
      for(let j=1;j<=64&&image.size<size;j++)
        for(const r of roots){tryAbscissa(r+pk*BigInt(j),1n);tryAbscissa(r-pk*BigInt(j),1n);}
    if(p===2n&&image.size<size)for(let a=-127;a<=127;a+=2)tryAbscissa(BigInt(a),2n);
    if(image.size!==size)throw Error('Unresolved local image at '+p);
    const labelsLocal=labels.map(x=>localClass(x,p));
    const columns=[...labelsLocal,...labelsLocal.map(x=>x<<bits)];
    for(let dual=1;dual<1<<(2*bits);dual++) {
      if([...image].some(y=>parity(dual&y)))continue;
      const row=columns.reduce((sum,c,j)=>sum|(BigInt(parity(c&dual))<<BigInt(j)),0n);
      if(row)rows.push(row);
    }
    local.push({p:String(p),witnesses,image:[...image].sort((a,b)=>a-b)});
  }
  const independent=reduceRows(rows);
  return {rankBound:2*n-independent.length-2,local,independent};
}


function buildSectors(B=150){
 const legs=[[0,1,2,3,4],[0,1,2,5,6,7,8],[3,4,5,6,7,8]],bad=[2n,3n,5n,11n,23n,67n],chars=[];for(let p=5;p<1000;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,j)=>j+2).some(j=>p%j===0))continue;let sq=new Set(Array.from({length:p},(_,j)=>j*j%p));chars.push([BigInt(p),sq])}
 const out=[];for(let n=1;n<=B;n++)for(let v of [BigInt(n),-BigInt(n)]){let d=8n+10n*v-v*v,F=v**4n+76n*v*v+64n,G=5n*v*v-2n*v-40n,H=v*v-4n*v-8n,raw=[v-4n,v+2n,F,v,G,H,v-6n,3n*v+4n,d];if(raw.includes(0n))continue;
  let ranks=[],wits=[];for(let j=0;j<3;j++){let vals=[-1n,...bad,...legs[j].map(i=>raw[i])],basis=[],w=[];for(let[p,sq]of chars){let s=vals.map(x=>Number((x%p+p)%p));if(s.includes(0))continue;let a=s.reduce((z,v,i)=>z+(sq.has(v)?0:2**i),0);for(let i=0;i<vals.length&&a;i++)if(a>>i&1){if(basis[i])a^=basis[i];else{basis[i]=a;w.push(Number(p));break}}if(w.length===vals.length)break;}ranks.push(w.length);wits.push(w);if(w.length!==vals.length)break;}
  if(ranks.length!==3||ranks[0]!==12||ranks[1]!==14||ranks[2]!==13)continue;
  const P=6n*(v-4n)*(v+2n)*F,Q=4n*v*G*G;out.push({v:String(v),roots:[String(P),String(Q)],wits});}
 return out;
}

function verifySectors(cert){
 const engine=factorEngine(),universal=buildSectors(250),picked=new Map(universal.map(s=>[s.v,s])),ps=[2n,3n,5n,11n,23n,67n],ks=[1n,-1n];for(const p of ps)ks.push(...ks.map(k=>p*k));
 const key=a=>JSON.stringify(a);if(new Set(cert.cases.map(r=>r.k)).size!==128||ks.some(k=>!cert.cases.some(r=>r.k===String(k))))throw Error('missing character');if(key(universal.filter(s=>cert.cases.some(r=>r.v===s.v)))!==key(cert.specializations))throw Error("specialization witnesses");let witnesses=0;
 for(const r of cert.cases){const s=picked.get(r.v);if(!s)throw Error('missing universal injection');let k=BigInt(r.k),rt=[0n,...s.roots.map(x=>k*BigInt(x))].sort((a,b)=>a<b?-1:1),p=rt[1]-rt[0],q=rt[2]-rt[0];if(p.toString()!==r.p||q.toString()!==r.q)throw Error('specialized roots');
  const one=splitSelmer(p,q,engine);if(one.rankUpper!==0||key(one.support)!==key(r.primes))throw Error('primary rank');
  const two=selmer({p:String(p),q:String(q),primes:one.support});if(two.rankBound!==0)throw Error('independent rank');
  witnesses+=two.local.reduce((c,v)=>c+v.witnesses.length,0);
 }
 if(witnesses!==3888)throw Error('local image witnesses');return {classes:ks.length,distinctFibers:new Set(cert.cases.map(r=>r.v)).size,independentWitnesses:witnesses};
}

export {verifySectors, splitSelmer, selmer};

