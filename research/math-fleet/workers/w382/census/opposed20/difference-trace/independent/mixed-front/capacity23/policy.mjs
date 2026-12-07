export function partitionUpper(cap){
 const values=new Uint8Array(1<<23);
 for(let m=0;m<values.length;m++){
  let best=23;
  for(let k=3;k<=20;k++)best=Math.min(best,cap[m&((1<<k)-1)]+cap[m>>>k]);
  best=Math.min(best,cap[m&1]+cap[(m>>>1)&1048575]+cap[m>>>21],cap[m&3]+cap[(m>>>2)&1048575]+cap[m>>>22],cap[m&3]+cap[(m>>>2)&524287]+cap[m>>>21]);
  values[m]=best;
 }
 return values;
}
export function lines23(){
 const rows=[];for(let d=1;d<=7;d++)for(let a=0;a+3*d<23;a++){
  const b=1<<a;rows.push([b|(b<<d)|(b<<(2*d))|(b<<(3*d)),b,b<<d,b<<(2*d),b<<(3*d)]);}
 return rows;
}
export function policy23(cap,upper){
 const rows=lines23(),reason=new Uint8Array(1<<23),depth=reason.slice(),size=new Uint32Array(1<<23);
 const hist=Array(24).fill(0),work=Array(24).fill(0),raw=[];let worst=0,worstMask=0,previous=0,records=0;
 for(let x=0;x<reason.length;x++){
  const target=cap[x];if(upper[x]===target){hist[0]++;continue;}
  let best=30,count=1e9,choice=-1;
  for(let j=0;j<rows.length;j++){const row=rows[j];if((row[0]&x)!==row[0])continue;
   let h=1,n=1;for(let k=1;k<5;k++){const child=x^row[k];if(upper[child]>target){h=Math.max(h,1+depth[child]);n+=size[child];}}
   if(h<best||(h===best&&n<count)){best=h;count=n;choice=j;if(h===1&&n===1)break;}}
  if(choice<0)throw Error('no geometric cutoff');reason[x]=choice+1;depth[x]=best;size[x]=count;
  let gap=x-previous;previous=x;while(gap>=128){raw.push(128+gap%128);gap=Math.floor(gap/128);}raw.push(gap,reason[x]);
  records++;hist[best]++;work[best]+=count;if(count>worst){worst=count;worstMask=x;}
 }
 return {bytes:Uint8Array.from(raw),stats:{records,hist,work,worst_expanded_upper:worst,worst_mask:worstMask}};
}
export function refinements(cap,upper){
 const rows=lines23(),rounds=[];let current=upper;
 for(let t=1;t<=4;t++){const next=Uint8Array.from(current);let before=0,remaining=0;const hard=[];
  for(let x=0;x<cap.length;x++){if(current[x]===cap[x])continue;before++;let v=current[x];
   for(const [e,a,b,c,d] of rows){if((x&e)!==e)continue;v=Math.min(v,Math.max(current[x^a],current[x^b],current[x^c],current[x^d]));if(v===cap[x])break;}
   if(v<cap[x])throw Error('underestimate');next[x]=v;if(v>cap[x]){remaining++;if(t>=3)hard.push([x,cap[x],v]);}}
  rounds.push({round:t,before,remaining,hard});current=next;
 }
 return rounds;
}
export function verifyPolicy(cap,upper,bytes){
 const lines=lines23(),reason=new Uint8Array(cap.length),witness=new Uint32Array(cap.length);let previous=0,j=0,records=0;
 while(j<bytes.length){let x=0,b=1;for(;;){if(j>=bytes.length)throw Error('short gap');const y=bytes[j++];x+=(y&127)*b;if(y<128)break;b*=128;}
  if(!x||j>=bytes.length)throw Error('invalid delta');previous+=x;const r=bytes[j++];if(previous>=cap.length||r<1||r>77||(previous&lines[r-1][0])!==lines[r-1][0])throw Error('invalid row');
  reason[previous]=r;records++;}
 function proved(m,t,fuel){if(upper[m]<=t)return true;if(!fuel||!reason[m])return false;
  const row=lines[reason[m]-1];for(let k=1;k<5;k++)if(!proved(m^row[k],t,fuel-1))return false;return true;}
 let negatives=0;for(let m=0;m<cap.length;m++){let w=m;
  for(let y=m;y;y&=y-1){const z=m^(y&-y);if(cap[z]===cap[m]){w=witness[z];break;}}
  let count=0;for(let y=w;y;y&=y-1)count++;if((m&w)!==w||count!==cap[m])throw Error('false lower');
  for(let d=1;d<=7;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))throw Error('lower has physical AP');witness[m]=w;
  if(!proved(m,cap[m],4))throw Error('failed upper');if(cap[m]){if(proved(m,cap[m]-1,4))throw Error('incorrect strict predecessor');negatives++;}}
 return {records,upper_checks:cap.length,lower_witnesses:cap.length,strict_predecessor_rejections:negatives};
}