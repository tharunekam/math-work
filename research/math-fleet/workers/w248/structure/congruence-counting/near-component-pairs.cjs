'use strict';
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
function nearPair(Ashapes,Bshapes,numA,numB,threshold=1025){
 const canon=a=>a.find(x=>x)!==undefined&&a.find(x=>x)<0?a.map(x=>-x):a,I=[1,0,0,1],S=[0,1,-1,0],T=[1,1,0,1],V=[1,-1,0,1],M=[S,T,V],key=x=>x.join();
 const mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const inv=a=>canon([a[3],-a[1],-a[2],a[0]]),delta=a=>canon([a[0],-a[1],-a[2],a[3]]);
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 function neighborhood(A){let m=new Map;for(const a of A)for(const b of [I,...M]){let y=mul(a,b);m.set(key(y),y);}return [...m.values()];}
 let seen=new Set([key(I)]),layer=[I],walks=[];for(let k=1;k<=4;k++){let next=[];for(let a of layer)for(let b of M){let y=mul(a,b),ky=key(y);if(!seen.has(ky)){seen.add(ky);next.push(y);}}layer=next;if(k>=3)walks.push(...next);}
 let arrangements=0,disjoint=0,both=0,upper=0,unresolved=[];
 for(let A of Ashapes){let NA=neighborhood(A),firstInv=inv(A[0]);for(let B0 of Bshapes)for(let reflect of [false,true]){
  let B=reflect?B0.map(delta):B0,NB=neighborhood(B),placements=new Map;
  for(const x of A)for(const w of walks)for(const y of B){const g=mul(mul(x,w),inv(y));placements.set(key(g),g);}
  for(let g of placements.values()){
   arrangements++;const X=[...A,...B.map(y=>mul(g,y))],N=[...NA,...NB.map(y=>mul(g,y))],ids=new Set(N.map(key));
   if(ids.size!==N.length||N.length!==2*(numA+numB)-1)continue;
   disjoint++;const maxN=Math.max(...N.flatMap(b=>b.map(Math.abs)));
   function covers(h){
    for(let x of X){const v=mul(h,x);if(ids.has(key(v)))continue;
      if(Math.max(...v.map(Math.abs))+maxN<threshold)return false;
      const possible=N.some(b=>[-1,1].some(sign=>{let g=0;for(let j=0;j<4;j++){g=gcd(g,Math.abs(v[j]-sign*b[j]));if(g>0&&g<threshold)return false;}return !g||g>=threshold;}));
      if(!possible)return false;
    }return true;
   }
   let su=false,tu=false;
   for(const z of N){let h=mul(z,firstInv),tr=Math.abs(h[0]+h[3]);upper=Math.max(upper,tr);
    const sr=!tr||tr>=threshold,tt=key(h)!==key(I)&&(tr===2||tr+2>=threshold);
    if((sr||tt)&&covers(h)){if(sr)su=true;if(tt)tu=true;}
   }
   if(su&&tu){both++;if(unresolved.length<3)unresolved.push({A,B,g});}
  }
 }}
 return {numA,numB,arrangements,disjoint,both,upper,unresolved};
}
function embeds(A,B,N0=1025){const canon=a=>a.find(x=>x)<0?a.map(t=>-t):a,mul=(a,b)=>canon([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]),iv=a=>canon([a[3],-a[1],-a[2],a[0]]),M=[[1,0,0,1],[0,1,-1,0],[1,1,0,1],[1,-1,0,1]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),ref=a=>canon([a[0],-a[1],-a[2],a[3]]);let fits=0,checked=0;for(let a of A)for(let b0 of B)for(let b of [b0,b0.map(ref)]){let N=Array.from(new Map(b.flatMap(v=>M.map(t=>{let z=mul(v,t);return [z.join(),z]}))).values());let fit=N.some(z=>{let h=mul(z,iv(a[0]));return a.every(v=>{let w=mul(h,v);return N.some(y=>[-1,1].some(s=>{let g=0;for(let j=0;j<4;j++)g=gcd(g,Math.abs(w[j]-s*y[j]));return g===0||g>=N0;}));});});if(fit)fits++;checked++;}return {fits,checked};}
function exceptionalPair(a,b){
 const shapes=k=>enumerateCandidates(k,false,{slack:k===5?2:k<=8?1:0,shapesOnly:true}).owned;
 const large=shapes(a),small=shapes(b);
 const result=nearPair(large,small,a,b);
 const far=embeds(large,small);if(far.fits)throw Error('far image can enter smaller neighborhood');
 result.farTests=far.checked;
 if(result.both||!result.disjoint)throw Error('potential close-component obstruction');
 delete result.unresolved;return result;
}
if(require.main===module)console.log(exceptionalPair(13,6));
module.exports={exceptionalPair};
