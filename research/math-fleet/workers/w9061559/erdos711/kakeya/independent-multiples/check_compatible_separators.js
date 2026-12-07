"use strict";
function audit() {
 let seed=0x7115e9;
 function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
 const count={families:0,rows:0,inducedMasks:0,hereditaryAccepted:0,hereditaryRejected:0,cliques:0,crtChecks:0,siteLevelChecks:0,separatorChecks:0,weightedChecks:0,intervalGraphCases:0,hugeOffsetCases:0,negativeControls:0,failures:0};
 function assert(c,msg){if(!c)throw Error(msg);}
 function bits(m){const a=[];for(let i=0;m;i++,m>>>=1)if(m&1)a.push(i);return a;}
 function size(m){let c=0;while(m){m&=m-1;c++;}return c;}
 function gcd(a,b){while(b){[a,b]=[b,a%b];}return a<0n?-a:a;}
 function eg(a,b){if(!b)return [a,1n,0n];const [g,x,y]=eg(b,a%b);return[g,y,x-a/b*y];}
 const mod=(a,b)=>(a%b+b)%b;
 function rows(ds,starts,k){return ds.map((d,i)=>({d:BigInt(d),a:starts[i],sites:Array.from({length:k},(_,j)=>starts[i]+BigInt(j*d))}));}
 function graph(R){return R.map((r,i)=>R.reduce((m,t,j)=>i!==j&&r.sites.some(x=>t.sites.includes(x))?m|(1<<j):m,0));}
 function sandwich(R,H){for(let i=0;i<R.length;i++)for(let j=i+1;j<R.length;j++){
   const adj=!!(H[i]&(1<<j)),same=!!(H[j]&(1<<i));
   if(adj!==same || (R[i].sites.some(x=>R[j].sites.includes(x))&&!adj) || (adj&&mod(R[i].a-R[j].a,gcd(R[i].d,R[j].d))!==0n))return false;
 }return true;}
 function comp(H,m){const out=[];while(m){let z=m&-m, todo=z;m^=z;while(todo){const b=todo&-todo;todo^=b;const i=31-Math.clz32(b),more=H[i]&m;m^=more;z|=more;todo|=more;}out.push(z);}return out;}
 function clique(H,m){for(const i of bits(m))if((H[i]&m)!==(m^(1<<i)))return false;return true;}
 function separator(H,m){const v=size(m);for(let z=m;z;z=(z-1)&m)if(clique(H,z)){const c=comp(H,m^z);if(c.every(x=>2*size(x)<=v))return[z,c];}return null;}
 function crt(R,ids){let x=0n,p=1n;for(const i of ids){const {a,d}=R[i],g=gcd(p,d);assert(mod(a-x,g)===0n,"inconsistent clique");const [h,u]=eg(p/g,d/g);assert(h===1n,"inverse");x+=p*mod((a-x)/g*u,d/g);p=p/g*d;x=mod(x,p);}
 for(const i of ids){assert(mod(x-R[i].a,R[i].d)===0n,"CRT witness");count.crtChecks++;}return x;}
 function union(R,m){const s=new Set();for(const i of bits(m))for(const x of R[i].sites)s.add(x);return s;}
 function weight(M,r,P){let x=1n;while(x**6n<BigInt(M*r))x++;if(P>1){let y=1n;while(y**18n*BigInt(P)<BigInt(M)**6n)y++;if(y<x)x=y;}return x;}
 function inspect(R,H,tag){assert(sandwich(R,H),"bad sandwich");count.families++;count.rows+=R.length;const full=(1<<R.length)-1,table=new Map();
 for(let m=1;m<=full;m++){count.inducedMasks++;table.set(m,separator(H,m));}
 if([...table.values()].some(x=>!x)){count.hereditaryRejected++;return;}
 count.hereditaryAccepted++;
 if(tag==="interval")count.intervalGraphCases++;
 for(const mask of [full,full&(1|((1<<R.length)-1)^ (1<<rand(R.length)))].filter(Boolean)){
   const layers=[];let active=[mask],depth=0,covered=0;
   while(active.length){let next=[],layer=[];const whole=new Set();
     for(const m of active){assert(size(m)*(2**depth)<=size(mask),"balance");const [z,c]=table.get(m);assert(clique(H,z),"separator clique");assert(!(covered&z),"duplicate row");covered|=z;count.separatorChecks++;count.cliques++;crt(R,bits(z));
       for(const x of union(R,m)){assert(!whole.has(x),"components share site");whole.add(x);count.siteLevelChecks++;}
       const s=union(R,z).size;layer.push([size(z),s]);next.push(...c);}
     assert(whole.size<=union(R,mask).size,"layer support");layers.push(layer);active=next;depth++;
   }
   assert(covered===mask,"coverage");
   const M=size(mask)+rand(20), S=BigInt(union(R,mask).size), m=BigInt(size(mask));
   for(const P of [1,2,7,31,127]){
      let A=0n,B=1n,cost=0n;
      for(let l=0;l<layers.length;l++){const rmax=Math.floor(M/2**l);assert(rmax>=1,"level domain");const W=weight(M,rmax,P);cost+=W;
       for(const [r,s] of layers[l]){const w=weight(M,r,P);assert(w<=W,"monotonicity");const den=w*BigInt(s);if(BigInt(r)*B>A*den){A=BigInt(r);B=den;}}}
      assert(m*B<=A*S*cost,"weighted separator transfer");count.weightedChecks++;
   }
 }
 }
 for(let t=0;t<260;t++){const m=4+rand(6), k=2+rand(7),ds=[];while(ds.length<m){let d=1+rand(70);if(!ds.includes(d))ds.push(d);}
   let starts=ds.map(d=>BigInt(rand(181)-90));let offset=t%11===0?10n**85n:0n;if(offset){starts=starts.map(a=>a+offset);count.hugeOffsetCases++;}
   const R=rows(ds,starts,k);inspect(R,graph(R),"actual");
 }
 for(let t=0;t<140;t++){const m=5+rand(5),k=2+rand(7),ds=[];while(ds.length<m){const d=1+rand(60);if(!ds.includes(d))ds.push(d);}
    const big=t%7===0?-(10n**85n):0n;if(big)count.hugeOffsetCases++;
    const R=rows(ds,ds.map(d=>big+BigInt(d*(rand(21)-10))),k);
    const H=R.map((r,i)=>R.reduce((a,e,j)=>i!==j && r.sites[0]<=e.sites.at(-1)&&e.sites[0]<=r.sites.at(-1)?a|(1<<j):a,0));
    inspect(R,H,"interval");
 }
 for(let p of [7,11,17,23]){const m=6,k=4,ds=Array.from({length:m},(_,i)=>p*(i+1));const R=rows(ds,ds.map((d,i)=>BigInt(i)),k);const H=graph(R);assert(H.every(a=>a===0),"phase components");inspect(R,H,"phase-separated");}
 const cyc=[18,5,10,20,9];assert(separator(cyc,31)===null,"C5 control");count.negativeControls++;
 let R=rows([2,3],[0n,0n],4);assert(!sandwich(R,[0,0]),"omitted-edge control");count.negativeControls++;
 R=rows([2,4],[0n,1n],4);assert(!sandwich(R,[2,1]),"incompatible-edge control");count.negativeControls++;
 return {...count,seed:"0x7115e9",scope:"Exact BigInt finite graph and CRT replay; no Lean or analytic verdict."};
}
console.log(JSON.stringify(audit(),null,2));
