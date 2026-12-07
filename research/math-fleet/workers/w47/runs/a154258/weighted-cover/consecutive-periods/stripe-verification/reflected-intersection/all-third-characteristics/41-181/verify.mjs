import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync('binary-masses.json'));
const t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const f41=fib(41,132),f181=fib(181,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:181},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(f181[2*h+12*i]+f181[2*g+12*j]**2)%181][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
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
 const {R,labels}=grids(k), masks=new Map;for(let p=0;p<41;p++)for(let r=0;r<181;r++){let v=0n;for(let t=0;t<64;t++){const l=labels[t];if(!guaranteed(R[l.phase][r],l.m[p],3))v|=1n<<BigInt(t);}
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
function small(d,k,remaining){const {labels}=grids(k);const F=[3,7,23].map(p=>fib(p,121));const Qs=[[241,5],[2161,5],[103681,3]];const all=[];const H=1n<<60n;let count=0,pass=0,min=H;
 for(const [p,q] of Qs){const f=fib(p,12*4*q+12);const risk=new Map;
 for(let l=0;l<labels.length;l++){const [h,g,a,b]=[labels[l].h,labels[l].g,(l%4)>>1,l%2];for(let u=a;u<4;u+=2){const by=new Map;
 for(let i=u;i<4*q;i+=4)for(let j=b;j<2*q;j+=2){const r=(f[2*h+12*i]+f[2*g+12*j]**2)%p;by.set(r,(by.get(r)??0)+1);}
 for(const [r,n] of by)if(n>=(q===3?2:3)){if(!risk.has(r))risk.set(r,[]);risk.get(r).push([l,h,g,u,b]);}
 }}
 for(const [r,rr] of risk){if(rr.length<=1)continue;
 for(const [r41,r181,s,ws,mask,used,m] of remaining){const orig=BigInt(mask);let allowed=0;
 for(const [l,h,g,u,b] of rr)if(!(orig>>BigInt(l)&1n))for(let v=b;v<4;v+=2){const rv=[s%3,Math.floor(s/3)%7,Math.floor(s/21)];if([3,7,23].every((pr,z)=>(F[z][2*h+12*u]+F[z][2*g+12*v]**2)%pr!==rv[z]))allowed++;}
 const beta=BigInt(d.survival[k])+BigInt(d.prefix[k][s]-1112)*H/4096n;const gap=beta-BigInt(used+allowed)*H/256n;
 if(gap<min)min=gap;count+=ws.length;if(gap>0n){pass+=ws.length;continue;}all.push([r41,r181,s,ws,p,r,mask,used,allowed]);}
 }}return {count,pass,min:String(min),all};}
function directFinite(d,k,input,t55){const G=grids(k),S=1n<<60n,fs=[3,7,23].map(p=>fib(p,90)),out=[];let min=S,ok=0,total=0;const cache=new Map;
 for(const [r41,r181,s,ws,p,r] of input){const q=p===103681?3:5;
  const f=fib(p,12*4*q+12);
  for(const w of ws){let bad=0;for(let l=0;l<64;l++){const c=G.labels[l],{h,g}=c,a=(l%4)>>1,b=l%2;
   for(let x=a;x<4;x+=2){let mask=0;for(let i=x;i<4*q;i+=4)for(let j=b;j<2*q;j+=2)if((f[2*h+12*i]+f[2*g+12*j]**2)%p===r)mask|=1<<(q*(i%q)+j%q);
    const tq=q===3?mask:0,qu=(q===5?mask:0)|c.m[r41],ua=c.W[w]&~qu,nT=3-pc(tq),nQ=t55[(6*h+g)*55+w]-pc(qu&c.W[w]);let danger=nT<=0||nQ<=0;
    const ar=G.R[c.phase][r181];if(!danger)for(let z=1;z<512;z++)if(!(tq&z)&&pc(z)===nT){let common=ua;for(let j=0;j<9&&common;j++)if(z>>j&1)common&=ar[j];if(pc(common)>=nQ){danger=true;break;}}
    if(danger){const vv=[s%3,Math.floor(s/3)%7,Math.floor(s/21)];for(let y=b;y<4;y+=2)if([3,7,23].every((pr,n)=>(fs[n][2*h+12*x]+fs[n][2*g+12*y]**2)%pr!==vv[n]))bad++;}
   }}
   const beta=BigInt(d.survival[k])+BigInt(d.prefix[k][s]-1112)*S/4096n,gap=beta-BigInt(bad)*S/256n;
   total++;if(gap<min)min=gap;if(gap>0n)ok++;else out.push([r41,r181,s,w,p,r,bad]);
 }}return {total,ok,min:String(min),out};}
function newerFacts(){
 const gc=(a,b)=>b?gc(b,a%b):a,modpow=(a,n,p)=>{let z=1n;for(;n;n>>=1n){if(n&1n)z=z*a%p;a=a*a%p;}return z;};
 const parents=[
 ['115561578124838522881',[[2,12],[3,4],[5,1],[7,2],[23,2],[47,2],[1103,2]]],
 ['23725145626561',[[2,6],[3,3],[5,1],[7,2],[23,1],[47,2],[1103,1]]],
 ['281490241',[[2,6],[3,1],[5,1],[29,1],[10111,1]]],
 ['1999653272832963841',[[2,8],[3,1],[5,1],[60589,1],[8594679559,1]]]
 ];
 const proof=[];
 for(const [str,parts] of parents){
  const p=BigInt(str),n=p-1n;let prod=1n;const cert=[];
  for(const [q,e] of parts){for(let i=2;i*i<=q;i++)if(q%i===0)throw Error('composite leaf');prod*=BigInt(q)**BigInt(e);
   let a=2n;while(modpow(a,n,p)!==1n||gc((modpow(a,n/BigInt(q),p)-1n+p)%p,p)!==1n){if(++a>1000n)throw Error('Lucas witness');}cert.push([q,e,Number(a)]);}
  if(prod!==n)throw Error('wrong predecessor factorization');proof.push([str,cert]);
 }
 function gcdState(d){let a=0n,b=1n;for(let j=0;j<6*d;j++)[a,b]=[b,a+b];return gc(a,b-1n);}
 const peaks=[],products=[];
 for(const [d,ps] of [[96,[parents[0][0]]],[160,parents.slice(1).map(q=>q[0])]]){
  let M=gcdState(d);for(const q of [2,3,5])if(d%q===0){const sub=gcdState(d/q);for(let v=gc(M,sub);v>1n;v=gc(M,sub))M/=v;}
  if(ps.reduce((x,p)=>x*BigInt(p),1n)!==M)throw Error('missing new order root');products.push([d,String(M)]);
  for(const str of ps)for(let k=0;k<2;k++){const q=d===96?3:5,P=BigInt(str),f=[0n,1n],I=16,J=8;while(f.length<12*I*q+12)f.push((f.at(-1)+f.at(-2))%P);const by=new Map;let peak=0,labels=0;
   for(const [h,g] of phases(k))for(let a=0;a<I;a++)for(let b=0;b<J;b++){let freq=new Map;for(let i=a;i<I*q;i+=I)for(let j=b;j<J*q;j+=J){const r=(f[2*h+12*i]+f[2*g+12*j]**2n)%P;freq.set(r,(freq.get(r)??0)+1);}
    for(const [r,n] of freq){if(n>peak)peak=n;if(n>=(q===3?2:3))by.set(r,(by.get(r)??0)+1);}labels++;}
   const maximum=Math.max(0,...by.values());if(128*maximum>labels)throw Error('new order high density');peaks.push([k,str,peak,maximum,labels]);
  }}
 return {certificates:proof,products,peaks};
}
function columnAudit(){const a=[];for(let k=0;k<2;k++){const {R}=grids(k);let max=0;for(const phase of R)for(const mat of phase){let high=0;for(let y=0;y<25;y++){let n=0;for(const row of mat)n+=row>>y&1;if(n>=2)high++;}if(high>max)max=high;}if(max>2)throw Error('high column count');a.push(max);}return a;}
const facts=newerFacts(),cases=[];
for(let k=0;k<2;k++){
 const base=simple(k,data),q=refine(k,data,t55,0,1e5,base.unresolved),fit=small(data,k,q.open),done=directFinite(data,k,fit.all,t55),S=1n<<60n;
 let min128=S,min6=S;for(const [r41,r181,s,ws,mask,used,m] of q.open){
  const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][s]-1112)*S/4096n,live=beta-BigInt(used)*S/256n;
  const g128=live-S/128n,g6=live-BigInt(m)*S/4096n;
  if(g128<min128)min128=g128;if(g6<min6)min6=g6;
 }
 if(base.total!==41*181*483||q.tests!==(base.total-base.pass)*55||min128<=0n||min6<=0n||done.out.length)throw Error('incomplete range');
 cases.push({parity:k,coarse:[base.masks,base.total,base.pass,base.term],mod55:[q.tests,q.passes,q.open.length],minimum_large_case_margins:[String(min128),String(min6)],finite_mass:[fit.count,fit.pass,fit.all.length],final_biclique:[done.total,done.ok,done.min]});
}
console.log(JSON.stringify({new_order_facts:facts,two_hit_columns:columnAudit(),cases}));
