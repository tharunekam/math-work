'use strict';
function audit(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 const par=x=>{x^=x>>>16;x^=x>>>8;x^=x>>>4;return (0x6996>>>(x&15))&1};
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const lines=[];for(let a=1;a<8;a++)for(let b=a+1;b<8;b++)if(b<(a^b))lines.push([a,b,a^b]);
 const es=lines.flatMap(([a,b,c])=>[[a,b],[a,c],[b,c]]);
 const e=(a,b)=>a===0||b===0?0:1<<es.findIndex(([x,y])=>x===Math.min(a,b)&&y===Math.max(a,b));
 const planes=[];for(let i=0;i<7;i++){const [a,b]=lines[i];for(let z=0;z<8;z++){const P=[z,z^a,z^b,z^a^b].sort((x,y)=>x-y);if(z!==P[0])continue;planes.push({i,ms:P.map((_,k)=>{const [x,y,w]=P.filter((_,j)=>j!==k);return e(x,y)^e(x,w)^e(y,w)})});}}
 const reps=[0,1,8],counts=reps.map(()=>new Uint32Array(512)),slices=reps.map(()=>new Uint32Array(512*3*16));
 for(let g=0;g<1<<21;g++){let z=0,o=0;for(const p of planes){let a=par(g&p.ms[0]);if(par(g&p.ms[1])===a&&par(g&p.ms[2])===a&&par(g&p.ms[3])===a){if(a)o|=1<<p.i;else z|=1<<p.i;}}for(let i=0;i<3;i++)if((z&reps[i])===z&&!(o&reps[i])){const k=g&511;counts[i][k]++;for(let b=0;b<3;b++){let s=0;for(let j=0;j<4;j++)s|=(g>>(9+3*j+b)&1)<<j;slices[i][k*48+16*b+s]++;}}}
 let mins=[[1,1],[1,1],[1,1],[1,1]],args=[],tests=[0,0,0,0],zero=[0,0,0,0],minState=[1,1],zeroHist={},minHalf=8;
 for(let i=0;i<3;i++)for(let k=0;k<512;k++)if(counts[i][k])for(let b=0;b<3;b++){
  let z=0;for(let s=0;s<16;s++){let n=slices[i][k*48+16*b+s];if(!n)z++;else if(n*minState[1]<minState[0]*counts[i][k])minState=[n,counts[i][k]];}zeroHist[z]=(zeroHist[z]||0)+1;
  for(let a=0;a<4;a++)for(let v=0;v<2;v++){let n=0;for(let s=0;s<16;s++)if((s>>a&1)===v&&slices[i][k*48+16*b+s])n++;minHalf=Math.min(minHalf,n);}
  for(let a=0;a<4;a++)for(let mask=0;mask<16;mask++)if(!(mask>>a&1))for(let t=0;t<16;t++)if((t&mask)===t)for(let v=0;v<2;v++){
   let n=0,d=0;for(let s=0;s<16;s++)if((s&mask)===t){const q=slices[i][k*48+16*b+s];d+=q;if((s>>a&1)===v)n+=q;}if(!d)continue;let w=pop(mask);if(!n)zero[w]++;tests[w]++;if(n*mins[w][1]<mins[w][0]*d){mins[w]=[n,d];args[w]=[i,k,b,a,mask,t,v]}
  }
 }
 for(let w=0;w<3;w++){const [n,d]=[[127,448],[4,33],[2,23]][w];assert(mins[w][0]*d===mins[w][1]*n,'conditional sharp min');}
 assert(minState[0]*484===minState[1]&&minHalf===6,'positive slice minima');
 // Independent inclusion-exclusion. The 4 projection coordinates are
 // appended as symbolic tags (bits 22..25), and eliminated against
 // the original affine system and then against one another.
 const freeMask=(1<<21)-512;let ieKeys=0,ieEntries=0;
 for(let i=0;i<3;i++){
  const acc=new Int32Array(512*48);
  for(let S=0;S<1<<14;S++){
   const basis=new Int32Array(21),res=[];let rank=0,bad=false;
   const reduce=(row,B)=>{for(let b=20;b>=9;b--)if((row&(1<<b))&&B[b])row^=B[b];return row};
   for(let j=0;j<14&&!bad;j++)if(S&(1<<j))for(let k=0;k<3;k++){
    const p=planes[j],row=reduce(p.ms[k]|(((reps[i]>>p.i)&1)<<21),basis),f=row&freeMask;
    if(f){basis[31-Math.clz32(f)]=row;rank++}else if(row===1<<21){bad=true;break}else if(row)res.push(row);
   }
   if(bad)continue;
   const project=[];
   for(let b=0;b<3;b++){
    const B=new Int32Array(21),R=[];let q=0;
    for(let j=0;j<4;j++){const row=reduce(reduce(1<<(9+3*j+b),basis)|(1<<(22+j)),B),f=row&freeMask;if(f){B[31-Math.clz32(f)]=row;q++}else R.push(row);}
    assert(rank+q<=12,'projection rank');project.push({R,w:(par(S)?-1:1)*2**(12-rank-q)});
   }
   for(let k=0;k<512;k++)if(res.every(row=>par(row&k)===(row>>>21))){
    ieKeys++;
    for(let b=0;b<3;b++){const {R,w}=project[b];for(let s=0;s<16;s++)if(R.every(row=>par((row&511)&k)^par((row>>>22)&s)^((row>>21)&1) ? false:true))acc[k*48+b*16+s]+=w;}
   }
  }
  for(let j=0;j<acc.length;j++){assert(acc[j]===slices[i][j],`IE mismatch ${i} ${j} ${acc[j]} ${slices[i][j]}`);ieEntries++;}
 }
 return {graphs:1<<21,mins,args,tests,zero,minState,zeroHist,minHalf,ieKeys,ieEntries};
}
console.log(JSON.stringify(audit()));
