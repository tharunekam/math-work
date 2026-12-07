export function frameGraph(roots,clauses) {
 const N=roots.length,Z=Math.ceil(N/32),a=Array.from({length:N},()=>new Uint32Array(Z)),o=Array.from({length:N},()=>new Uint32Array(Z));
 const split=(r)=>{const x=BigInt('0x'+r);return[Number(x&4294967295n)|0,Number(x>>32n)|0];};
 const state=roots.map((root,j)=>{let l=0,h=0,r=0,s=0;for(const c of root){const i=c>>1,b=1<<(i%32);if(i<32){l|=b;if(c%2)r|=b;}else{h|=b;if(c%2)s|=b;}}const q=clauses?.[j],f=q?split(q.required||'0'):[0,0];return[l,h,r,s,l|f[0],h|f[1],q?.pairs?.map(split)||[]];});
 function flag(M,i,j){M[i][j>>5]|=1<<(j%32);M[j][i>>5]|=1<<(i%32);}
 let opposite=0,adjacent=0;for(let i=0;i<N;i++)for(let j=0;j<i;j++){const x=state[i],y=state[j],lo=x[0]&y[0],hi=x[1]&y[1];
  if(!lo&&!hi){if((x[4]&y[4])||(x[5]&y[5])||x[6].some(([l,h])=>!(l&~y[4])&&!(h&~y[5]))||y[6].some(([l,h])=>!(l&~x[4])&&!(h&~x[5])))continue;flag(o,i,j);opposite++;}
  else if(((!hi&&!(lo&(lo-1)))||(!lo&&!(hi&(hi-1))))&&(((x[2]^y[2])&lo)||((x[3]^y[3])&hi))){flag(a,i,j);adjacent++;}}
 function pop(w){w=w-((w>>>1)&0x55555555);w=(w&0x33333333)+((w>>>2)&0x33333333);return(((w+(w>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
 function census(){const mates=Array(N).fill(0),pairs=[],set=new Uint32Array(Z);let square=0,loss=0;for(let i=0;i<N;i++)for(let j=0;j<i;j++)if((o[i][j>>5]>>>(j%32))&1){for(let w=0;w<Z;w++)set[w]=a[i][w]&a[j][w];let count=0;
   for(let w=0;w<Z;w++){let v=set[w];while(v){const b=v&-v,x=(w<<5)+31-Math.clz32(b);v^=b;for(let z=0;z<Z;z++)count+=pop(set[z]&o[x][z]);}}
   if(count%2)throw Error('asymmetric opposite table');count/=2;if(count){mates[i]++;mates[j]++;pairs.push([j,i,count]);square+=count;}else loss++;}
   if(square%2)throw Error('asymmetric axis exchange');return{N,opposite,adjacent,pairs,removed:loss,unsupplied:mates.map((v,i)=>v?-1:i).filter(i=>i>=0),frames:square/2};}
 function partners(i,j){const ids=[];for(let w=0;w<Z;w++){let v=a[i][w]&a[j][w];while(v){const b=v&-v;ids.push(w*32+31-Math.clz32(b));v^=b;}}return ids;}
 function oppositePair(i,j){return Boolean((o[i][j>>5]>>>(j%32))&1);}
 return{census,partners,oppositePair};
}
