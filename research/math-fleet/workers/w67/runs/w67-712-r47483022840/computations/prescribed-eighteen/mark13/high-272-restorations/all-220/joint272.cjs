'use strict';
const {system,twinGroups}=require('./restoration.cjs'),{localBasis,rowSearch,pop}=require('./bitset.cjs');
function joint272(word){
 const g=system(15,word),Q=Array.from({length:13},(_,i)=>i+2),L=localBasis(g,Q),groups=twinGroups(g,Q).map(a=>a.map(x=>x-2)),Arow=Q.map(i=>Q.reduce((s,j,k)=>s|(g.bits[(1<<i)|(1<<j)|1]<<k),0)),Brow=Q.map(i=>Q.reduce((s,j,k)=>s|(g.bits[(1<<i)|(1<<j)|2]<<k),0)),f=Q.map(i=>(g.bits[3|(1<<i)]?60:62)-g.degree[i]),wide=256;
 const unionS=272-g.degree[0]-g.degree[1]+11+62-220,rMin=59-g.degree[0],bMin=59-g.degree[1],ordered=[];
 for(const group of groups)for(let i=1;i<group.length;i++)ordered.push([group[i-1],group[i]]);
 const wordsets=condition=>{const bits=new Uint32Array(wide);for(let a=0;a<8192;a++)if(condition(a))bits[a>>>5]|=1<<(a&31);return bits;};
 const symmetry=ordered.map(([i,j])=>wordsets(a=>!(a>>i&1)||(a>>j&1))),card=Array.from({length:14},(_,b)=>wordsets(a=>pop[a]>=rMin&&pop[a]<=11&&pop[a]+b>=unionS)),cache=Q.map(()=>new Map),profile=new Uint32Array(wide);
 const partial=new Uint16Array(13),available=new Int16Array(13),lower=new Int8Array(13),ret=[],second=[];
 let total=1;for(const c of groups)total*=(c.length+1)*(c.length+2)*(c.length+3)/6;
 let candidates=0,n1=0,n2=0,rowSystems=0,acceptedMasks=0;
 for(let b=0;b<8192;b++){const nb=pop[b];if(nb<bMin||nb>11)continue;
   let ok=true;const constraints=[];for(let j=0;j<ordered.length;j++){const[x,y]=ordered[j],i=b>>x&1,k=b>>y&1;if(i>k){ok=false;break;}if(i===k)constraints.push(symmetry[j]);}
   if(!ok)continue;for(let i=0;i<13;i++){const bi=b>>i&1,s=L.base[i]&~(bi?Brow[i]&b:0);partial[i]=s;const d=pop[s]-f[i]+bi,K=Arow[i]&s;if(d< -1){ok=false;break;}if(d>=0&&d+1>=pop[K])continue;
     const key=K*32+d+2;let z=cache[i].get(key);if(!z){z=wordsets(a=>(a>>i&1)?pop[a&K]<=d+1:d>=0);cache[i].set(key,z);}constraints.push(z);}
   if(!ok)continue;rowSystems++;for(let k=0;k<wide;k++){let h=card[nb][k];for(let j=0;h&&j<constraints.length;j++)h&=constraints[j][k];profile[k]=h;}
   for(let u=0;u<wide;u++)for(let y=profile[u];y;y=(y&(y-1))>>>0){const a=32*u+31-Math.clz32(y&-y),na=pop[a],want=62-na-nb;acceptedMasks++;
     let sum=0;for(let i=0;i<13;i++){const x=a>>i&1;available[i]=partial[i]&~(x?Arow[i]&a:0);lower[i]=f[i]-x-(b>>i&1);sum+=pop[available[i]];}
     if(sum<2*want)continue;candidates++;const emit=out=>rows=>{for(let i=0;i<13;i++)if(pop[rows[i]]+(a>>i&1)+(b>>i&1)>11)return;
       let z='';for(const[i,j]of g.pairs)z+=i===0?(j===1?0:a>>(j-2)&1):i===1?b>>(j-2)&1:rows[i-2]>>(j-2)&1;out.push(z);};
     n1+=rowSearch(L,available,lower,want,false,emit(ret));n2+=rowSearch(L,available,lower,want,true,emit(second));
   }
 }
 ret.sort();second.sort();if(ret.length!==second.length||ret.some((x,i)=>x!==second[i]))throw Error('link enumeration mismatch');
 return{physical:ret,ternary:{patterns:total,candidates,nodes:n1,positive:ret.length},binary:{patterns:total,candidates,nodes:n2,positive:ret.length},filter:{rowSystems,acceptedMasks}};
}
module.exports={joint272};
