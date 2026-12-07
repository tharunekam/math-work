import {endpointMinimum} from './audit-sharp-prices.mjs';
import {pentagonParts} from './weighted-pentagon-menu.mjs';

const sum=a=>a.reduce((s,x)=>s+x,0),dot=(a,b)=>a.reduce((s,x,k)=>s+x*b[k],0);

// The prior entrywise portfolio already rules out simultaneous positive coefficients
// on a pair with nonzero residual. Reprice only the possible support of each
// nonbalanced zero-diagonal corner. Other receivers can receive different witnesses.
export function eliminateContactVertices(contact,nb,{limit=10000}={}) {
  const n=nb.length,V=contact.vertices,S=V.map(sum),edges=V.map(()=>new Set()),H=new Map(),records=[],open=[];
  const bond=(i,j)=>i===j||edges[i].has(j);
  for(const [i,j] of contact.contacts){edges[i].add(j);edges[j].add(i);}
  function choices(i){
    if(H.has(i))return H.get(i);
    const v=V[i],z=endpointMinimum(v,nb);
    if(50*z.best>z.den)throw Error('physical corner exceeds the registered theorem');
    const options=z.minimizers.map(([mask,pivot,r])=>{
      const y=v.map(()=>0);z.sites.forEach((k,j)=>{y[k]=(mask>>j&1)?2*v[k]:pivot===j?r:0;});
      let full=0,p=n;for(let k=0;k<n;k++)if(y[k]){if(y[k]===2*v[k])full|=1<<k;else p=k;}
      return {y,d:nb.map(t=>y.reduce((s,a,k)=>s+a*((t>>k)&1),0)),code:(n+1)*full+p};
    });
    const val={options,sharp:(50*z.best===z.den)};H.set(i,val);return val;
  }
  const wide=new Map();
  function extra(i){
    if(wide.has(i))return wide.get(i);
    const cap=V[i],total=S[i],sites=cap.map((x,k)=>x?k:-1).filter(x=>x>=0),l=sites.length,count=2**l;
    const rows=sites.map(a=>sites.reduce((m,b,k)=>m|(((nb[a]>>b)&1)<<k),0)),masses=new Float64Array(count),energies=new Float64Array(count),opts=[];
    function take(mask,p,r,e){
      if(50*e>4*total*total)return;
      const y=cap.map(()=>0);let f=0;
      sites.forEach((a,k)=>{if(mask>>k&1){y[a]=2*cap[a];f|=1<<a;}else if(p===k)y[a]=r;});
      const code=(n+1)*f+(p===-1?n:sites[p]);
      opts.push({y,d:nb.map(t=>y.reduce((s,a,k)=>s+a*((t>>k)&1),0)),code,strict:50*e<4*total*total,e});
    }
    for(let m=0;m<count;m++){
      if(m){const j=31-Math.clz32(m&-m),prev=m&(m-1);masses[m]=masses[prev]+cap[sites[j]];energies[m]=energies[prev]+cap[sites[j]]*masses[prev&rows[j]];}
      const r=total-2*masses[m];if(!r)take(m,-1,0,4*energies[m]);
      if(r<=0)continue;
      for(let k=0;k<l;k++)if(!(m>>k&1)&&r<2*cap[sites[k]])take(m,k,r,4*energies[m]+2*r*masses[m&rows[k]]);
    }
    opts.sort((a,b)=>a.e-b.e);wide.set(i,opts);return opts;
  }
  function portfolio(T,pivot,expanded=false){
    const input=new Map(T.map(i=>[i,expanded?extra(i).filter(x=>i!==pivot||x.strict):choices(i).options]));
    let states=0;
    function solve(dom){
      if(++states>limit)return null;
      for(let changed=true;changed;){
        changed=false;
        for(const i of T)for(const j of T)if(i!==j&&bond(i,j)){
          const after=dom.get(i).filter(x=>dom.get(j).some(y=>25*dot(x.d,y.y)<=4*S[i]*S[j]));
          if(!after.length)return null;
          if(after.length<dom.get(i).length){dom.set(i,after);changed=true;}
        }
      }
      let best=Infinity,site=-1;
      for(const i of T){const k=dom.get(i).length;if(k>1&&k<best){best=k;site=i;}}
      if(site<0)return Object.fromEntries(T.map(i=>[i,dom.get(i)[0].code]));
      for(const opt of dom.get(site)){const next=new Map(dom);next.set(site,[opt]);const out=solve(next);if(out)return out;}
      return null;
    }
    return solve(input);
  }
  const bad=V.map((v,i)=>pentagonParts(v,nb)?-1:i).filter(i=>i>=0);
  const excluded=new Set();
  let todo=bad.slice();
  for(let pass=0;todo.length;pass++){
    const next=[],was=excluded.size;
    for(const i of todo){
      if(choices(i).sharp){open.push({index:i,reason:'sharp nonpentagon'});continue;}
      const T=[i,...edges[i]].filter(k=>!excluded.has(k)).sort((a,b)=>a-b);
      const reduced=T.length!==edges[i].size+1;
      const pol=portfolio(T,i)||portfolio(T,i,true);
      if(pol){records.push({i,...(reduced?{after:true}:{}),policy:pol});excluded.add(i);continue;}
      const nodes={};
      function refine(t){
        const key=t.join(',');
        if(Object.hasOwn(nodes,key))return nodes[key]!==null;
        const proof=portfolio(t,i)||portfolio(t,i,true);
        if(proof){nodes[key]={policy:proof};return true;}
        let p=null;
        for(const a of t)for(const b of t)if(!bond(a,b)){p=[a,b];break;}
        if(!p){nodes[key]=null;return false;}
        const a=t.filter(x=>x!==p[0]),b=t.filter(x=>x!==p[1]);
        nodes[key]={apart:p};const x=refine(a),y=refine(b);return x&&y;
      }
      if(refine(T)){records.push({i,...(reduced?{after:true}:{}),subsets:nodes});excluded.add(i);}
      else next.push(i);
    }
    if(next.length&&excluded.size===was){open.push(...next.map(index=>({index,reason:'unpriced clique'})));break;}
    todo=next;
  }
  return {records,open};
}
