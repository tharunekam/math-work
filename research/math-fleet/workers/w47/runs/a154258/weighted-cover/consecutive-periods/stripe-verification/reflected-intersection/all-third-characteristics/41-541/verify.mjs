import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync('binary-masses.json'));
const t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const f41=fib(41,132),f541=fib(541,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:541},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(f541[2*h+12*i]+f541[2*g+12*j]**2)%541][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
 R.push(tab);for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const m=new Uint32Array(41);for(let i=a;i<10;i+=2)for(let j=b;j<10;j++)if((j&1)===b)m[(f41[2*h+12*i]+f41[2*g+12*j]**2)%41]|=1<<(5*(i%5)+j%5);
 const raw=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(fs[z][2*h+12*i]+fs[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:55},(_,w)=>{let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(fs[z+3][2*h+12*i]+fs[z+3][2*g+12*j]**2)%p!==w%p))mask|=1<<(5*i+j);return mask;});
 labels.push({h,g,m,low,W,phase:R.length-1});}
 }return {R,labels};}
function guaranteed(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(tAllowed>>a&1)for(let b=0;b<a;b++)if(tAllowed>>b&1){if(pc((mat[a]|mat[b]|row)&allowed)<=maxHit)continue;
 if(bad[a]&bad[b])return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function simple(k,data){
 const {R,labels}=grids(k), masks=new Map;for(let p=0;p<41;p++)for(let r=0;r<541;r++){let v=0n;for(let t=0;t<64;t++){const l=labels[t];if(!guaranteed(R[l.phase][r],l.m[p],3))v|=1n<<BigInt(t);}
 let a=masks.get(v);if(!a){a=[];masks.set(v,a);}a.push([p,r]);}
 const unresolved=[];let min=1n<<60n,pass=0,tests=0;
 for(const [mask,choices] of masks)for(let sig=0;sig<483;sig++){
 const S=1n<<60n;let used=0,m=0;for(let i=0;i<64;i++)if(mask>>BigInt(i)&1n)used+=labels[i].low[sig];else if(labels[i].low[sig])m++;
 const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][sig]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(Math.max(32,m))*S/1024n;tests+=choices.length;
 if(gap<min)min=gap;if(gap>0n){pass+=choices.length;continue;}unresolved.push([String(mask),sig,choices]);}
 return {masks:masks.size,total:tests,pass,term:unresolved.length,gap:String(min),unresolved};
}
function refine(k,data,t55,lo,hi,original){
 const {R,labels}=grids(k), by=new Map;
 for(const [mask,sig,choices] of original)for(const pair of choices){const key=pair.join(',');if(!by.has(key))by.set(key,[]);by.get(key).push(sig);}
 const all=[...by],S=1n<<60n, open=[];let tests=0,passes=0,min=S,gaps=new Map;
 for(const [key,sigs] of all.slice(lo,hi)){const [p,r]=key.split(',').map(Number),masks=new Map;
  for(let w=0;w<55;w++){let v=0n;for(let j=0;j<64;j++){const l=labels[j],support=t55[(6*l.h+l.g)*55+w];if(!guaranteed(R[l.phase][r],l.m[p],support-3,l.W[w]))v|=1n<<BigInt(j);}
   let a=masks.get(v);if(!a){a=[];masks.set(v,a);}a.push(w);}
  for(const [mask,ws] of masks){let B=[];for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)B.push(j);
    for(const sig of sigs){let used=0,m=0;for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)used+=labels[j].low[sig];else if(labels[j].low[sig])m++;
    const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][sig]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(Math.max(32,m))*S/1024n;tests+=ws.length;
    if(gap<min)min=gap;if(gap>0n){passes+=ws.length;continue;}open.push([p,r,sig,ws,String(mask),used,m]);}
  }
 }
 return {n:all.length,tests,passes,min:String(min),open};
}
function columnAudit(){const a=[];for(let k=0;k<2;k++){const {R}=grids(k);let max=0;for(const phase of R)for(const mat of phase){let high=0;for(let y=0;y<25;y++){let n=0;for(const row of mat)n+=row>>y&1;if(n>=2)high++;}if(high>max)max=high;}if(max>2)throw Error('high column count');a.push(max);}return a;}
const cases=[];for(let k=0;k<2;k++){const b=simple(k,data),r=refine(k,data,t55,0,1e6,b.unresolved);if(b.total!==41*541*483||r.tests!==55*(b.total-b.pass)||r.tests!==r.passes||r.open.length||BigInt(r.min)<=0n)throw Error('uncovered binary bound');cases.push({parity:k,coarse:[b.masks,b.total,b.pass,b.term],conditioned:[r.tests,r.passes,r.open.length,r.min]});}console.log(JSON.stringify({two_hit_column_max:columnAudit(),cases}));
