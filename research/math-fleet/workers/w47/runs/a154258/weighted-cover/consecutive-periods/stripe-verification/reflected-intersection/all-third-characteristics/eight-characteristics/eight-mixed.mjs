import {readFileSync} from 'node:fs';const data=JSON.parse(readFileSync('binary-masses.json','utf8')),t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
let Pleft=103681,Pmixed,orderNine;
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const fLeft=fib(Pleft,164),fMixed=fib(Pmixed,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:Pmixed},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(fMixed[2*h+12*i]+fMixed[2*g+12*j]**2)%Pmixed][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
 R.push(tab);for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const m=new Uint32Array(Pleft);for(let i=a;i<12;i+=2)for(let j=b;j<6;j+=2)m[(fLeft[2*h+12*i]+fLeft[2*g+12*j]**2)%Pleft]|=1<<(3*(i%3)+j%3);
 const raw=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(fs[z][2*h+12*i]+fs[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:55},(_,w)=>{let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(fs[z+3][2*h+12*i]+fs[z+3][2*g+12*j]**2)%p!==w%p))mask|=1<<(5*i+j);return mask;});
 labels.push({h,g,m,low,W,phase:R.length-1});}
 }return {R,labels};}
function guaranteed(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const sz=3-pc(row);if(sz<2)return false;const available=511&~row;const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(available>>a&1)for(let b=0;b<a;b++)if(available>>b&1){if(pc((mat[a]|mat[b])&allowed)<=maxHit)continue;
 if(sz===2||(bad[a]&bad[b]))return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function ternarySafe(mat,row,maxHit,allowed=33554431){
 if(pc(row)>1)return false;
 let bad=0;for(let y=0;y<25;y++)if(allowed>>y&1){let m=row;for(let d=0;d<9;d++)if(mat[d]>>y&1)m|=1<<d;
 if(pc(m)>1)bad++;}
 return bad <= maxHit+2;
}
function simple(k,data){
 const {R,labels}=grids(k),S=1n<<60n,flags=new Map;
 const good=labels.map((l,t)=>{const by=new Map;for(const u of l.m)if(!by.has(u)){const row=new Uint8Array(Pmixed);for(let r=0;r<Pmixed;r++)row[r]=!(orderNine?ternarySafe:guaranteed)(R[l.phase][r],u,3);by.set(u,row);}return by;});
 let total=0,pass=0,term=0;
 const reps=new Map;for(let p=0;p<Pleft;p++){let key=labels.map(l=>l.m[p]).join(',');if(!reps.has(key))reps.set(key,[]);reps.get(key).push(p);}
 for(const occ of reps.values()){const p=occ[0],rows=labels.map((l,t)=>good[t].get(l.m[p]));
   for(let r=0;r<Pmixed;r++){let m0=0,m1=0;for(let t=0;t<32;t++){m0|=rows[t][r]<<t;m1|=rows[32+t][r]<<t;}const key=(m0>>>0)+','+(m1>>>0);let item=flags.get(key);
    if(item===undefined){const mask=BigInt(m0>>>0)+(BigInt(m1>>>0)<<32n),failing=[];for(let sig=0;sig<483;sig++){let used=0,m=0;for(let j=0;j<64;j++)if(mask>>BigInt(j)&1n)used+=labels[j].low[sig];else if(labels[j].low[sig])m++;
      const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][sig]-1112)*S/4096n,gap=beta-BigInt(used)*S/256n-BigInt(Math.max(32,m))*S/1024n;if(gap<=0n)failing.push(sig);}
     item={mask,failing,pairs:[]};flags.set(key,item);}
    total+=483*occ.length;pass+=(483-item.failing.length)*occ.length;if(item.failing.length)for(const px of occ)item.pairs.push([px,r]);
   }}
 const unresolved=[];for(const {mask,failing,pairs} of flags.values())for(const sig of failing)unresolved.push([String(mask),sig,pairs]);
 return {total,pass,masks:flags.size,term:unresolved.length,unresolved};
}
function refine(k,data,t55,lo,hi,original){
 const {R,labels}=grids(k), by=new Map;
 for(const [mask,sig,choices] of original)for(const pair of choices){const key=pair.join(',');if(!by.has(key))by.set(key,[]);by.get(key).push(sig);}
 const all=[...by],S=1n<<60n, open=[];let tests=0,passes=0,min=S,gaps=new Map;
 for(const [key,sigs] of all.slice(lo,hi)){const [p,r]=key.split(',').map(Number),masks=new Map;
  for(let w=0;w<55;w++){let v=0n;for(let j=0;j<64;j++){const l=labels[j],support=t55[(6*l.h+l.g)*55+w];if(!(orderNine?ternarySafe:guaranteed)(R[l.phase][r],l.m[p],support-3,l.W[w]))v|=1n<<BigInt(j);}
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
const out=[];for(Pmixed of [181,541])for(const k of [0,1]){orderNine=false;const b=simple(k,data),q=refine(k,data,t55,0,2e7,b.unresolved);orderNine=true;const z=simple(k,data);if(b.total!==103681*Pmixed*483||q.tests!==55*(b.total-b.pass)||q.open.length||z.total!==z.pass)throw Error('coverage');out.push([Pmixed,k,[b.total,b.pass,b.masks],[q.tests,q.passes,q.open.length],[z.total,z.pass,z.masks]]);}console.log(JSON.stringify(out));
