// node long_slot_obstructions.js
'use strict';
function check(value,message){if(!value)throw Error(message);}
function pop(z){let k=0;while(z){z&=z-1;k++;}return k;}
function example(n,balance){
 const N=2**n,all=N-1,edge=(x,i)=>i*N+(x&~(1<<i));
 const next=i=>(i+1)%n,prev=i=>(i+n-1)%n;
 const lowPinned=(x,i)=>{const y=x&~(1<<i);return y===(1<<next(i))||y===(1<<prev(i));};
 const added=new Set(),taken=new Set();
 if(balance)for(let i=0;i<n;i++){
   let k=0;for(let x=0;x<N && k<2;x++)if(!(x&(1<<i)) && pop(x)>=5 && (pop(x)&1) && !taken.has(x) && !taken.has(x^(1<<i))){
     taken.add(x);taken.add(x^(1<<i));added.add(edge(x,i));k++;
   }check(k===2,'high-layer reserve');
 }
 const parent=(s,x,i)=>{if(lowPinned(x,i))return 0;if(added.has(edge(x,i)))return 1;
   return (pop(x&~(1<<i))&1)^s;};
 const rows=[Array(n).fill(0),Array(n).fill(0)],parentFaces=[Array(5).fill(0),Array(5).fill(0)];
 for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){
  for(let s=0;s<2;s++)rows[s][i]+=parent(s,x,i);
  for(let j=i+1;j<n;j++)if(!(x&(1<<j)))for(let s=0;s<2;s++){
   const z=parent(s,x,i)+parent(s,x,j)+parent(s,x^(1<<i),j)+parent(s,x^(1<<j),i);
   parentFaces[s][z]++;
  }
 }
 check(parentFaces.every(h=>!h[4]),'parent square');
 for(let i=0;i<n;i++)check(rows[0][i]+rows[1][i]===N/2-(balance?0:2),'marginal');
 let physical=0,faceTests=0,oddCycle=0;
 for(let a=0;a<n;a++){
   const b=next(a);check([parent(0,0,a)+parent(1,0,a),parent(0,0,b)+parent(1,0,b),parent(0,1<<b,a)+parent(1,1<<b,a),parent(0,1<<a,b)+parent(1,1<<a,b)].join(',')==='1,1,0,0','cycle');oddCycle++;
 }
 for(let frozen=0;frozen<n;frozen++)for(const fixedBit of [0,1]){
   const phase=Array(n).fill(0),flips=new Set(),path=[];
   if(!fixedBit){
     for(let p=0;p<n-1;p++){const i=(frozen+1+p)%n;path.push(i);phase[i]=p&1;}
     for(let p=1;p<path.length-1;p++){
       const [a,b,c]=path.slice(p-1,p+2),T=(1<<a)|(1<<b)|(1<<c);
       flips.add(edge(T,a));flips.add(edge(T,b));
     }
   }else phase[next(frozen)]=1;
   function child(s,x,i){
     const e=edge(x,i);if(lowPinned(x,i))return 0;if(added.has(e))return 1;
     return s^(pop(x&~(1<<i))&1)^phase[i]^Number(flips.has(e));
   }
   for(let x=0;x<N;x++)if(((x>>frozen)&1)===fixedBit)for(let i=0;i<n;i++)if(i!==frozen && !(x&(1<<i))){
     check(child(0,x,i)+child(1,x,i)===parent(0,x,i)+parent(1,x,i),'facet physical counts');physical++;
     for(let j=i+1;j<n;j++)if(j!==frozen && !(x&(1<<j)))for(let s=0;s<2;s++){
       const k=child(s,x,i)+child(s,x,j)+child(s,x^(1<<i),j)+child(s,x^(1<<j),i);
       check(k>0&&k<4,'improper child at '+[n,frozen,fixedBit,x,i,j,s]);faceTests++;
     }
   }
 }
 return {n,balance,oddCycle,extraMatching:added.size,parentFaces,rows,properFacets:2*n,physical,faceTests};
}
console.log(JSON.stringify([example(5,false),example(7,false),example(9,true),example(11,true),example(13,true)],null,2));
