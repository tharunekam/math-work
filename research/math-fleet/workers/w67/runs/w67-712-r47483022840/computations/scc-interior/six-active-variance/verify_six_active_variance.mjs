import {readFileSync} from "node:fs";

function matrices(c,ar,br,w){const act=Array.from({length:3},(_,i)=>c>>(3*i)&7),col=Array.from({length:3},(_,j)=>act.reduce((v,r,i)=>v|(((r>>j)&1)<<i),0)),a=Array.from({length:7},(_,i)=>i).filter(k=>!act.includes(k)).filter((_,i)=>(ar>>i)&1),b=Array.from({length:7},(_,i)=>i+1).filter(k=>!col.includes(k)).filter((_,i)=>(br>>i)&1),rows=[...act,...a];for(let i=0;i<3;i++)for(let j=0;j<b.length;j++)rows[i]|=((b[j]>>i)&1)<<(3+j);for(let i=0;i<a.length;i++)rows[3+i]|=((w>>(i*b.length))&((1<<b.length)-1))<<3;return [rows,b.length+3];}
function distanceSource(all,L,W,mu,muDen,hi,A,C){const D=160*C,cross=2*D*mu/muDen,p0=D*A/(2*C),tau=2*p0;if(!Number.isInteger(cross)||!Number.isInteger(p0))throw Error("nonintegral scale");let base=0,numSmall=0,bestD=0;
for(let i=1;i<=7;i++)if((L>>(i-1))&1){const l=hi&&(i===1||i===2||i===4)?D/5:0;if(l>=tau)return[-1,0];base+=Math.max(0,l-p0)**2;numSmall++;}
for(let j=0;j<27;j++){let a=j%3,b=Math.floor(j/3)%3,c=Math.floor(j/9),price=D*(a+b+c),excess=cross-price,reachable=0,norm=0;for(let i=1;i<=7;i++){if(!(all&(1<<(i-1))))continue;let flag=(L>>(i-1))&1,k=2*((W>>(i-1))&1)-(i&1?a:0)-(i&2?b:0)-(i&4?c:0),lb=hi&&(i===1||i===2||i===4)?D/5:0,cen=Math.max(lb,p0),cap=flag?tau:D,floor=flag?lb:Math.max(tau,lb);reachable+=k>=0?k*cap:k*floor;if(flag){excess-=k*cen;if(!(k<0&&cen===lb))norm+=k*k;}else excess-=k>=0?k*D:k*floor;}
if(cross-price>=reachable)return[-1,0];
if(excess>0){if(!norm)return[-1,0];bestD=Math.max(bestD,Number(BigInt(excess)*BigInt(excess)/BigInt(norm)));}}
if(!Number.isSafeInteger(base+bestD))throw Error("square scale");return [base+bestD,numSmall];}
function exactPass(core,front,AA,BB){const inp=matrices,dist=distanceSource,cache=new Map,lossCache=new Map;
const floorDiv=(n,d)=>n>=0n?n/d:-((-n+d-1n)/d),ceilDiv=(n,d)=>-floorDiv(-n,d),S=1000000n;
function bound(A,C,E,N){const key=((A*80+C)*8+N)+":"+E;if(lossCache.has(key))return lossCache.get(key);const d=BigInt(160*C),a=BigInt(A),c=BigInt(C),u=Number(ceilDiv(S*(BigInt(N)*a*a*d*d-4n*c*c*BigInt(E)),80n*c*d*d));lossCache.set(key,u);return u;}
function test(all,L,W,mu,den,h,A,C){let key=[all,L,W,mu,den,+h,A,C].join(":");if(!cache.has(key))cache.set(key,dist(all,L,W,mu,den,h,A,C));return cache.get(key);}
const Hden=60n*BigInt(60-AA)*BigInt(60-BB),Hnum=BigInt(AA+BB)*Hden/20n-BigInt(AA*AA)*BigInt(60-AA)-BigInt(BB*BB)*BigInt(60-BB),H=Number(floorDiv(S*Hnum,Hden));
let winners=[],pending=[];
for(let [ar,br,w,highs]of front){let [rows,nb]=inp(core,ar,br,w),na=rows.length,cols=Array.from({length:nb},(_,j)=>rows.reduce((m,x,i)=>m|((1-((x>>j)&1))<<i),0)),pats=[rows.map(x=>7-(x&7)),cols.map(x=>7-(x&7))],masks=pats.map(p=>p.reduce((v,i)=>v|(1<<(i-1)),0)),wins=[cols.slice(3).map(b=>pats[0].reduce((v,m,i)=>v|((b&(1<<i))?(1<<(m-1)):0),0)),rows.slice(3).map(b=>pats[1].reduce((v,m,i)=>v|((b&(1<<i))?(1<<(m-1)):0),0))],rem=[];
for(let high of highs){let upper=[];for(let side=0;side<2;side++){let h=side===high,A=side===0?AA:BB,C=80-(side===0?BB:AA),all=masks[side],Y0=-1e12,Y1=-1e12;for(let L=all;;L=(L-1)&all){let[d,n]=test(all,L,all,h?11:5,h?5:4,h,A,C);if(d>=0){let hd=Infinity;for(let W of wins[side]){let[df]=test(all,L,W,1,1,h,A,C);if(df<0){d=-1;break;}d=Math.max(d,df);let[dx]=test(all,L,W,27,16,h,A,C);if(dx>=0)hd=Math.min(hd,dx);}if(d>=0){Y0=Math.max(Y0,bound(A,C,d,n));if(hd<Infinity)Y1=Math.max(Y1,bound(A,C,Math.max(d,hd),n));}}if(!L)break;}upper.push([Y0,Y1]);}let margin=H-Math.max(upper[0][0]+upper[1][1],upper[1][0]+upper[0][1])-1000000;if(margin>=0)winners.push([ar,br,w,high,AA,BB,margin]);else rem.push(high);}
if(rem.length)pending.push([ar,br,w,rem]);}
return {winners,pending};}
function verifySixActiveVariance(input,expected){
  const init={29:[],84:[],85:[]},lines=input.trim().split("\n");lines.shift();
  for(const line of lines){const [c,a,b,w,hi]=line.split("\t");init[c].push([+a,+b,+w,hi.split(",").map(Number)]);}
  const pairs=[[16,16],[18,18],[14,20],[20,14],[15,18],[18,15],[14,22],[22,14],[16,19],[19,16],[13,21],[21,13]],stats={cores:{}},residual=["core\tA_mask\tB_mask\tcross_word\thigh_side"];
  for(const c of [29,84,85]){let front=init[c],round=[],priced=0;
    for(const [a,b]of pairs){const out=exactPass(c,front,a,b);front=out.pending;priced+=out.winners.length;round.push([a,b,front.length]);}
    stats.cores[c]={afterEachPrice:round,remaining:front.length,pricedScenarios:priced};
    for(const [a,b,w,s]of front)residual.push([c,a,b,w,s.join(",")].join("\t"));
  }
  stats.remaining=residual.length-1;
  if(residual.join("\n")+"\n"!==expected)throw Error("residual mismatch");
  return stats;
}

const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
console.log(JSON.stringify(verifySixActiveVariance(read("six-active-orientations.tsv"),read("six-active-variance-residual.tsv")),null,2));
