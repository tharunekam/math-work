'use strict';
function audit(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const lines=[];for(let a=1;a<8;a++)for(let b=a+1;b<8;b++)if(b<(a^b))lines.push([a,b,a^b]);
 const edge=Array.from({length:8},()=>Array(8).fill(-1));
 lines.forEach(([a,b,c],j)=>[[a,b],[a,c],[b,c]].forEach(([x,y],i)=>edge[x][y]=edge[y][x]=3*j+i));
 const ps=lines.map(([a,b,c])=>{let x=1;while([a,b,c].includes(x))x++;return [x,x^a,x^b,x^c]});
 const pencils=Array.from({length:7},(_,i)=>lines.map((l,j)=>l.includes(i+1)?j:-1).filter(j=>j>=0));
 const types=[0,1,8], out=[];
 const weight=[256,192,144,108,81], bits=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 for(const t of types){
  const vals=Array.from({length:7},(_,j)=>Array.from({length:8},(_,i)=>i).filter(i=>i!==((t>>j&1)?7:0)));
  const profile=pencils.map(()=>new Uint32Array(512));
  const graphs=[],devs=[],keys=[];
  const slices=new Uint32Array(512*48);
  let visited=0;
  for(let n=0;n<7**7;n++){
   let v=n,g=0,d=0;
   for(let j=0;j<7;j++){const s=vals[j][v%7];v=Math.floor(v/7);g|=s<<(3*j);if(s!==((t>>j&1)?0:7))d|=1<<j;}
   visited++;
   const sign=(a,b,c)=>((g>>edge[a][b])^(g>>edge[a][c])^(g>>edge[b][c]))&1;
   let ok=true;
   for(let j=0;j<7;j++){const [a,b,c,e]=ps[j];const target=t>>j&1;if(sign(a,b,c)===target&&sign(a,b,e)===target&&sign(a,c,e)===target){ok=false;break}}
   if(!ok)continue;
   const ks=[];
   for(let l=0;l<7;l++){let k=0,p=0;for(let i=0;i<3;i++){let j=pencils[l][i];k|=(g>>(3*j)&7)<<(3*i);p|=1<<j;}ks.push(k);profile[l][k]+=weight[bits(d&~p)];}
   graphs.push(g);devs.push(d);keys.push(ks);
   const k=ks[0],w=weight[bits(d>>3)];
   for(let b=0;b<3;b++){let s=0;for(let j=0;j<4;j++)s|=(g>>(9+3*j+b)&1)<<j;slices[k*48+16*b+s]+=w;}
  }
  assert(visited===823543&&graphs.length===(t?321618:325311),"admissible count");
  const maxima=Array(8).fill(0n), witnesses=Array(8).fill(-1);
  let productTests=0;
  for(let i=0;i<graphs.length;i++){let j=1n;for(let l=0;l<7;l++)j*=BigInt(profile[l][keys[i][l]]);let d=bits(devs[i]);if(j>maxima[d]){maxima[d]=j;witnesses[d]=graphs[i];}assert(j*70n**BigInt(d)<=127714n**7n*57n**BigInt(d),"weighted product");productTests++;}
  let mins=[[1,1],[1,1],[1,1],[1,1]],minState=[1,1],minHalf=8,tests=[0,0,0,0];
  for(let k=0;k<512;k++)if(profile[0][k])for(let b=0;b<3;b++){
   const den=profile[0][k];const arr=Array.from(slices.slice(k*48+16*b,k*48+16*b+16));assert(arr.reduce((s,n)=>s+n,0)===den,"slice sum");
   for(const n of arr)if(n&&n*minState[1]<minState[0]*den)minState=[n,den];
   for(let a=0;a<4;a++)for(let v=0;v<2;v++){minHalf=Math.min(minHalf,arr.filter((n,s)=>n&&(s>>a&1)===v).length);}
   for(let a=0;a<4;a++)for(let mask=0;mask<16;mask++)if(!(mask>>a&1))for(let x=0;x<16;x++)if((x&mask)===x)for(let v=0;v<2;v++){
    let n=0,d=0;for(let s=0;s<16;s++)if((s&mask)===x){d+=arr[s];if((s>>a&1)===v)n+=arr[s];}if(!d)continue;const q=bits(mask);tests[q]++;if(n*mins[q][1]<mins[q][0]*d)mins[q]=[n,d];
   }
  }
  const bounds=[[22797,87538],[2592,24102],[1296,17289]];for(let j=0;j<3;j++)assert(mins[j][0]*bounds[j][1]>=mins[j][1]*bounds[j][0],"marginal bound");
  assert(minState[0]*93066>=minState[1]*162&&minHalf>=6,"support bounds");
  out.push({t,visited,admissible:graphs.length,productTests,maxima:maxima.map(String),witnesses,mins,minState,minHalf,tests});
 }
 const A=[[22797n,87538n],[2592n,24102n],[1296n,17289n]];
 const frac=(aa,sn,sd)=>{let n=1n,d=1n;for(const [a,b] of aa){n*=b**4n-2n*a*a*(b-a)*(b-a);d*=b**4n;}return [n*sd**4n-288n*sn**4n*d,d*sd**4n]};
 const [n,d]=frac(A,162n,93066n);assert(n>0n&&1000n*n<901n*d,"tilted crossing");
 const [n0,d0]=frac([[127n,448n],[4n,33n],[2n,23n]],1n,484n);assert(n0>0n&&1000n*n0<886n*d0,"old crossing");
 assert(127714n**200n*57n**163n*4n**652n*901n**50n<2n**2008n*256n**200n*70n**163n*3n**652n*1000n**50n,"tilted log bound");
 assert(1257n**200n*5n**163n*886n**50n<2n**2008n*6n**163n*1000n**50n,"unweighted log bound");
 return {types:out,weightedFactorNumerator:String(n),weightedFactorDenominator:String(d),oldFactorNumerator:String(n0),oldFactorDenominator:String(d0),exactEntropyUpper:"251/300",exactDeficitLower:"49/300"};
}
console.log(JSON.stringify(audit(),null,2));
