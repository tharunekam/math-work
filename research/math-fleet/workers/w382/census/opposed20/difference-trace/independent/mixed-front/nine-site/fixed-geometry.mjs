import {population32} from '../../frontier.mjs';
export function sharpCapacities(cap) {
 const aps=[];for(let d=1;d<=29;d++)for(let a=0;a+3*d<90;a++)aps.push([0,1,2,3].reduce((w,j)=>w|(1n<<BigInt(a+j*d)),0n));
 function bound(available,first,seed){
  const shift=BigInt(first),avail=BigInt(available)<<shift,permitted=avail|seed,edges=[];
  for(const row of aps){
   if((row&permitted)!==row)continue;
   const e=row&~seed;if(e===row)continue;if(!e)throw Error('seed contains progression');
   const m=Number(e>>shift);if((m&available)!==m||!m)throw Error('invalid projected row');edges.push(m);
  }
  edges.sort((a,b)=>population32(a)-population32(b)||a-b);
  const irreducible=[];for(const e of edges)if(!irreducible.some(x=>(x&e)===x))irreducible.push(e);
  const cache=new Map();
  function go(m){
   const value=cache.get(m);if(value!==undefined)return value;
   for(const e of irreducible)if((e&m)===e){
    let upper=0;for(let xs=e;xs;xs&=xs-1){const child=m^(xs&-xs);if(cap[child]>upper)upper=Math.max(upper,go(child));if(upper===cap[m])break;}
    cache.set(m,upper);return upper;
   }
   return cap[m];
  }
  return go(available);
 }
 return {bound,split(left,positive,avail,n){
  const p=BigInt(left)|(positive<<45n),b=BigInt(n);return [bound(Number(avail&((1n<<b)-1n)),45,p),bound(Number(avail>>b),45+n,p)];}};
}

export function fixedGeometry(left,cap,{budget=100000,sharp=true,allSites=false}={}){
 const M=(1n<<45n)-1n,N=(1n<<22n)-1n,geometry=sharpCapacities(cap);
 function permitted(positive){const w=BigInt(left)|(positive<<45n);let blocked=0n;
  for(let d=1n;d<=29n;d++){const a=w<<d,b=w<<(2n*d),c=w<<(3n*d),x=w>>d,y=w>>(2n*d),z=w>>(3n*d);blocked|=(a&b&c)|(a&b&x)|(a&x&y)|(x&y&z);}
  return M^((blocked>>45n)&M);}
 function budgetOf(av){const n=Number(av&N),f=Number(av>>22n);return [cap[n]+cap[f],cap[n+(f%2)*2**22]+cap[f>>>1]];}
 let nodes=0,leaves=0,depth=0,enhanced=0;
 function go(p,z,av,k){if(++nodes>budget)throw Error('budget');depth=Math.max(depth,k);const allowed=av&~z,u=budgetOf(allowed);
  const caseAt=(n,limits)=>{leaves++;return {positive:String(p),negative:String(z),split:n,limits};};
  if(Math.min(...u)<20)return caseAt(u[0]<=u[1]?22:23,null);
  if(sharp)for(const n of (u[0]<=u[1]?[22,23]:[23,22])){const v=geometry.split(left,p,allowed,n);if(v[0]+v[1]<20){enhanced++;return caseAt(n,v);}}
  let possible=allowed&~p;if(!allSites&&(possible&N))possible&=N;let chosen=0n,next=0n,best=Infinity;
  for(let xs=possible;xs;xs&=xs-1n){const q=xs&-xs,v=permitted(p|q),a=Math.min(...budgetOf(v&~z)),b=Math.min(...budgetOf(allowed^q)),score=allSites?1000*(a+b)+100*Math.max(a,b)+population32(Number(v&N))+population32(Number(v>>22n)):10*(a+b)+Math.max(a,b);if(score<best){best=score;chosen=q;next=v;}}
  if(!chosen){if(p.toString(2).replaceAll('0','').length<20)throw Error('lost site');const e=new Error('right witness');e.right=String(p);throw e;}
  return {site:44+chosen.toString(2).length,no:go(p,z|chosen,av,k+1),yes:go(p|chosen,z,next,k+1)};
 }
 const root=go(0n,0n,permitted(0n),0);return {left,nodes,leaves,enhanced,depth,root};
}