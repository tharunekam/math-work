"use strict";

function inverseCyclic(rmax,steps){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 function root(n){if(n<0n)return null;if(n<=1n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const q=(t+n/t)>>1n;if(q>=t)return t*t===n?t:null;t=q;}}
 const ps=[11n,13n,17n,19n,23n,29n,31n],sq=ps.map(p=>new Set(Array.from({length:Number(p)},(_,i)=>BigInt(i*i)%p)));
 const pass=n=>n>=0n&&ps.every((p,i)=>sq[i].has(n%p));
 function rat(n,d){if(d<0n){d=-d;n=-n;}const k=gcd(n,d);return[n/k,d/k];}
 const rows=new Map;
 for(let j=2;j<=rmax;j++){const k=j*j-1;for(let h=1;h*h<k;h++){if(k%h)continue;const a=BigInt(h),b=BigInt(k/h);
  for(const sg of [-1n,1n]){let prev=0n,c=a+b+2n*sg*BigInt(j);for(let i=1;i<=steps;i++){if(c>0n&&c!==a&&c!==b){
   const v=[a,b,c].sort((x,y)=>x<y?-1:1);rows.set(v.join('/'),v);} [prev,c]=[c,(4n*a*b+2n)*c-prev+2n*(a+b)];}}
 }}
 let checks=0,passSquares=0,valid=0,integerCyclic=0,maxDirect=0,two=0;const hist={},rich=[],complete=[],multi=[],controls=[];
 for(const values of rows.values()){const [aa,bb,cc]=values,C=aa*bb*cc;const edge=(i,j)=>1n+values[i]*values[j];const rr=[root(edge(1,2)),root(edge(0,2)),root(edge(0,1))];if(rr.includes(null))throw Error('Pell recurrence');const prod=rr.reduce((x,y)=>x*y),vsum=aa+bb+cc+2n*C,reg=[vsum-2n*prod,vsum+2n*prod].filter(x=>x>0n);
 const curves=new Map,whole=new Set(reg.map(String)),marks=new Set;
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){if(j===i)continue;let k=3-i-j;const a=values[i],b=values[j],c=values[k];
 for(const e of [-1n,1n])for(const f of [-1n,1n]){checks++;const s=1n+e*rr[i],t=1n+f*rr[j],ns=c*t*(c*t-a*s);
 if(!pass(ns)||root(ns)===null)continue;passSquares++;
 const [n,d]=rat(c*(c-b)-s*t,c*s*t);const N=values.reduce((u,v)=>u*(d+v*n),d);if(N<0n||root(N)===null)throw Error('Lasic cyclic coordinate failed at '+values+' '+n+'/'+d);
 if(n===0n||values.some(v=>d+v*n===0n))continue;valid++;curves.set(n+'/'+d,[String(n),String(d)]);if(n>0n&&n%d===0n){integerCyclic++;whole.add(String(n/d));marks.add(String(n/d));}
 }}
 if(curves.size){let record={abc:values.map(String),reg:reg.map(String),cyclic:[...curves.values()],inputs:[...whole],integralCyclic:[...marks]}; rich.push(record);if(curves.size>=2)multi.push(record);if(whole.size>maxDirect)maxDirect=whole.size;if(whole.size>=3)complete.push(record);if(marks.size)controls.push(record);}
 if(reg.length===2)two++;hist[curves.size]=(hist[curves.size]??0)+1;
 }
 return {rmax,steps,triples:rows.size,withTwoReg:two,checks,passSquares,valid,integerCyclic,maxDirect,hist,rich,complete,multi,controls};
}

function lokal(curve){
 const E=curve.roots,pr=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71],sq=pr.map(p=>{const a=new Set;for(let i=1;i<p;i++)a.add(i*i%p);return a;});
 function val(n,d){let z=0n;if(n<0n){z=1n;n=-n;}for(let i=0;i<pr.length;i++){let p=BigInt(pr[i]),a=n,b=d,k=0;while(a%p===0n){a/=p;k++;}while(b%p===0n){b/=p;k++;}
  let b0=2n<<BigInt(2*i);if(k%2)z|=b0;if(!sq[i].has(Number(a%p*b%p)))z|=b0<<1n;
 }return z;}
 function key([n,d]){let res=0n;for(let j=0;j<2;j++){let a=n-d*E[j],b=d;if(!a){a=(E[j]-E[(j+1)%3])*(E[j]-E[(j+2)%3]);b=1n;}res|=val(a,b)<<BigInt(j*(pr.length*2+1));}return res;}
 const piv=new Map,bs=[];const all=[...E.map(t=>[t,1n]),...curve.generators];for(let i=0;i<all.length;i++){let s=key(all[i]),t=s;while(t){const k=t.toString(2).length-1;if(!piv.has(k)){piv.set(k,t);bs.push([i,String(s)]);break;}t^=piv.get(k);}}
 return {rankLower:piv.size-2,basis:bs};}


function integralGroup(rec,radius,rankThreshold=0,skipLattice=false){
 const values=rec.abc.map(BigInt),[a,b,c]=values,C=a*b*c;
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 const g=values.reduce(gcd),ABC=values.map(v=>v/g);
 function rat(n,d=1n){if(!d)throw Error('zero denominator');if(d<0n){n=-n;d=-d;}const f=gcd(n,d);return[n/f,d/f];}
 const add=([a,b],[c,d])=>rat(a*d+b*c,b*d),sub=([a,b],[c,d])=>rat(a*d-b*c,b*d),mul=([a,b],[c,d])=>rat(a*c,b*d),div=([a,b],[c,d])=>rat(a*d,b*c),sq=x=>mul(x,x),neg=([a,b])=>[-a,b],eq=([a,b],[c,d])=>a===c&&b===d;
 function root(n){if(n<0n)return null;if(n<=1n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const z=(t+n/t)>>1n;if(z>=t)return t*t===n?t:null;t=z;}}
 const es=[-a*b,-b*c,-c*a].sort((x,y)=>x<y?-1:1),E=es.map(v=>rat(v)),AA=rat(-es.reduce((x,y)=>x+y)),BB=rat(es[0]*es[1]+es[1]*es[2]+es[2]*es[0]);
 function point(x){const [n,d]=E.map(e=>sub(x,e)).reduce(mul),u=root(n),v=root(d);if(u===null||v===null)throw Error('not a point');return [x,[u,v]];}
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[u,v]=Q;let m;
 if(eq(x,u)){if(!add(y,v)[0])return null;m=div(add(add(mul(rat(3n),sq(x)),mul(rat(2n),mul(AA,x))),BB),mul(rat(2n),y));}else m=div(sub(v,y),sub(u,x));
 const t=sub(sub(sub(sq(m),AA),x),u);return [t,sub(mul(m,sub(x,t)),y)];}
 const ks=BigInt(rec.scale??1)**2n;const P=point(rat(0n)),S=point(rat(ks)),rr=es.map(e=>rat(root(ks-e)));let H;
 for(let mask=0;mask<8;mask++){const r=rr.map((x,i)=>mask&(1<<i)?neg(x):x);if(!eq(r.reduce(mul),neg(S[1])))continue;
 const T=add(add(mul(r[0],r[1]),mul(r[1],r[2])),mul(r[2],r[0]));H=[add(S[0],T),sub(neg(S[1]),mul(r.reduce(add),T))];if(!eq(plus(H,H)[0],S[0]))throw Error('half');break;}
 const Xs=rec.cyclic.map(([n,d])=>point(rat(C*BigInt(n),BigInt(d)))),G=[P,H,...Xs],L=lokal({roots:es,generators:G.map(z=>z[0])}),base=lokal({roots:es,generators:[P[0],H[0]]}).rankLower;
 const positives=new Map();const verify=(x,why)=>{if(x<=0n)return;const y=root(ABC.reduce((s,v)=>s*(1n+v*x),1n));if(y===null)throw Error('bad positive');positives.set(String(x),{x:String(x),y:String(y),why});};
 const regQ=rec.reg.map(r=>Array.isArray(r)?r:[r,'1']);for(const [n,d] of regQ){const t=g*BigInt(n),v=BigInt(d);if(!(t%v))verify(t/v,'regular');}
 const regs=Array.from(positives.keys()),markers=new Set,cyclicPos=[];for(const [n,d]of rec.cyclic){const u=g*BigInt(n),v=BigInt(d);if(u>0n&&!(u%v)){cyclicPos.push(String(u/v));verify(u/v,'direct cyclic');}}
 const baseOut={abc:ABC.map(String),raw:rec.abc,rank:L.rankLower,base,regs,cyclicPos,basis:L.basis.map(([i])=>i)};
 if(skipLattice||L.rankLower<rankThreshold)return {...baseOut,checks:0,words:0,marks:[...positives.values()]};
 const tor=E.map(e=>[e,rat(0n)]),opp=P=>P?[P[0],neg(P[1])]:null;let checks=0,words=0;
 const test=(P,why)=>{if(!P)return;for(let i=-1;i<3;i++){let x=P[0];if(i>=0){let den=sub(x,E[i]);if(!den[0])continue;const d=rat((es[i]-es[(i+1)%3])*(es[i]-es[(i+2)%3]));x=add(E[i],div(d,den));}
  checks++;let candidate=rat(g*x[0],C*x[1]);if(candidate[0]>0n&&candidate[1]===1n)verify(candidate[0],why);}};
 // All raw generators, regular inputs and every signed pair, independent of the basis.
 const seeded=[...G,...regQ.map(([n,d])=>point(rat(C*BigInt(n),BigInt(d))))];for(let i=0;i<seeded.length;i++){test(seeded[i],'seed');for(let j=0;j<=i;j++){test(plus(seeded[i],seeded[j]),'seed sum');test(plus(seeded[i],opp(seeded[j])),'seed difference');}}
 // F2 basis selected after the torsion rows. Height reductions preserve its generated group modulo torsion.
 const B=L.basis.map(([i])=>i).filter(i=>i>=3).map(i=>G[i-3]);
 const score=P=>P?Math.max(P[0][0].toString(2).length,P[0][1].toString(2).length):0;
 for(let pass=0;pass<7;pass++){let improved=0;for(let i=0;i<B.length;i++){let opts=[B[i]];for(let j=0;j<B.length;j++)if(i!==j)opts.push(plus(B[i],B[j]),plus(B[i],opp(B[j])));
 let best=B[i],h=score(best);for(const u of opts)for(const t of [null,...tor]){const pt=plus(u,t);if(pt&&score(pt)<h){h=score(pt);best=pt;}}if(best!==B[i]){B[i]=best;improved++;}}
 if(!improved)break;}
 const powers=B.map(pt=>{const tab=[null];for(let n=1;n<=radius;n++)tab.push(plus(tab[n-1],pt));return tab;});
 function go(i,rem,pt,started){if(i===B.length){if(started&&pt){words++;test(pt,'basis L1');}return;}
 for(let n=started?-rem:0;n<=rem;n++){const u=n<0?opp(powers[i][-n]):powers[i][n];go(i+1,rem-Math.abs(n),plus(pt,u),started||n!==0);}}
 go(0,radius,null,false);return {...baseOut,radius,words,checks,marks:[...positives.values()]};
}

function generalized(kvals,rmax,steps,omit=new Set()){
 function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
 function rt(n){if(n<0n)return null;if(n<2n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const q=(t+n/t)>>1n;if(q>=t)return t*t===n?t:null;t=q;}}
 function rat(n,d){if(d<0n){n=-n;d=-d;}const g=gcd(n,d);return[n/g,d/g];}
 const ps=[7n,11n,13n,17n,19n,23n,29n],sq=ps.map(p=>new Set(Array.from({length:Number(p)},(_,i)=>BigInt(i*i)%p)));
 const pass=n=>n>=0n&&ps.every((p,i)=>sq[i].has(n%p));
 const pools=[],summary=[];let direct=[];
 for(const k0 of kvals){const k=BigInt(k0),k2=k*k,k4=k2*k2,R=new Map;
 for(let rr=k0+1;rr<=rmax;rr++){const prod=rr*rr-k0*k0;for(let d=1;d*d<prod;d++){if(prod%d)continue;const A=BigInt(d),B=BigInt(prod/d),r=BigInt(rr);
 for(const e of [-1n,1n]){let prev=0n,c=A+B+2n*e*r;for(let i=1;i<=steps;i++){
 if(c>0n&&A!==c&&B!==c&&gcd(gcd(gcd(A,B),c),k)===1n){const vs=[A,B,c].sort((a,b)=>a<b?-1:1);R.set(vs.join('/'),vs);}
 const n=(4n*A*B+2n*k2)*c;if(n%k2)break;[prev,c]=[c,n/k2-prev+2n*(A+B)];}
 }}}
 let tested=0,marked=0,twoReg=0,exact=0,trials=0,hist={},candidates=0;for(const vs of R.values()){const [A,B,C]=vs,g=vs.reduce(gcd),abc=vs.map(v=>v/g);if(omit.has(abc.join('/')))continue;tested++;
 const rs=[rt(B*C+k2),rt(A*C+k2),rt(A*B+k2)];if(rs.includes(null))throw Error('Pell generalization');
 const D=rs.reduce((s,z)=>s*z),U=k2*(A+B+C)+2n*A*B*C;const allreg=[U-2n*D,U+2n*D].filter(n=>n>0n).map(n=>rat(n,k4));
 const regs=allreg.filter(([n,d])=>g*n%d===0n).map(([n,d])=>String(g*n/d));if(regs.length>=2)twoReg++;
 const cyclic=new Map,iq=new Set;for(let i=0;i<3;i++)for(let j=0;j<3;j++){if(i===j)continue;const l=3-i-j,a=vs[i],b=vs[j],c=vs[l];
 for(const h of [-1n,1n])for(const f of [-1n,1n]){trials++;const s=k+h*rs[i],t=k+f*rs[j],ns=c*t*(c*t-a*s);
 if(!pass(ns)||rt(ns)===null)continue;exact++;const [n,d]=rat(c*(c-b)-s*t,c*s*t);const N=vs.reduce((v,x)=>v*(d+x*n),d);if(N<0n||rt(N)===null)throw Error('cyclic G');if(!n||vs.some(z=>d+z*n===0n))continue;cyclic.set(n+'/'+d,[String(n),String(d)]);if(n>0n&&g*n%d===0n)iq.add(String(g*n/d));}}
 hist[cyclic.size]=(hist[cyclic.size]??0)+1;if(cyclic.size){marked++;const row={scale:k0,abc:vs.map(String),reg:allreg.map(v=>v.map(String)),regs,cyclic:[...cyclic.values()],integral:[...iq]};pools.push(row);if(iq.size)direct.push(row);}
 }
 summary.push({scale:k0,raw:R.size,tested,twoReg,marked,trials,exact,hist});
 }return {kvals,rmax,steps,summary,pools,direct};
}

function inverseDivisor(maxC){
 const sieve=new Int32Array(maxC+2),pr=[];
 for(let i=2;i<sieve.length;i++){if(sieve[i])continue;pr.push(i);for(let j=i;j<sieve.length;j+=i)if(!sieve[j])sieve[j]=i;}
 function fac(n){const z=[];for(const p of pr){if(p*p>n)break;if(n%p)continue;let e=0;while(n%p===0){e++;n/=p;}z.push([p,e]);}if(n>1)z.push([n,1]);return z;}
 function ds(fs){const t=[1];for(const [p,e]of fs){const l=t.length;let a=1;for(let i=1;i<=e;i++){a*=p;for(let j=0;j<l;j++)t.push(a*t[j]);}}return t;}
 function root(n){if(n<2n)return n;let t=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const z=(t+n/t)>>1n;if(z>=t)return t*t===n?t:null;t=z;}}
 function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return a;}
 let scount=0,tcount=0,ncand=0,models=0;const hits=[],seeds=[],seen=new Set;for(let c=1;c<=maxC;c++){const C=BigInt(c),D=ds(fac(c).map(([p,e])=>[p,2*e]));
 for(let kk of D)for(const sg of [-1,1]){const s=sg*kk,k=c*c/s;if(s===2)continue;const S=BigInt(s),bnum=S*(S-2n);if(bnum%C)continue;const B=bnum/C;if(B<=0n||B===C)continue;const h=k-s+2;scount++;if(!h)continue;
 for(const t0 of ds(fac(Math.abs(h)))){const t=Math.sign(h)*t0,n=h/t;if(n<=1)continue;tcount++;const T=BigInt(t),anum=T*(T-2n);if(anum%C)continue;const A=anum/C;if(A<=0n||A===B||A===C)continue;const g=gcd(A,gcd(B,C)),cand=g*BigInt(n-1);if(cand%C)continue;const x=cand/C;ncand++;
 const r=root(A*B+1n);if(r===null)continue;models++;const vals=[A,B,C].sort((x,y)=>x<y?-1:1),cs=vals.map(z=>z/g);
 const y=root(cs.reduce((z,a)=>z*(1n+a*x),1n));if(y===null)continue;const key=cs.join('/')+':'+x;if(seen.has(key))continue;seen.add(key);
 const prod=r*(S>1n?S-1n:1n-S)*(T>1n?T-1n:1n-T),sum=A+B+C+2n*A*B*C,reg=[sum-2n*prod,sum+2n*prod].filter(v=>v>0n).map(v=>String(g*v));
 hits.push({a:String(A),b:String(B),c,s,t,x:String(x),y:String(y),primitive:cs.map(String),regular:reg});seeds.push({abc:vals.map(String),reg:reg.map(v=>String(BigInt(v)/g)),cyclic:[[String(x),String(g)]]});}
 }}
 return {maxC,scount,tcount,ncand,models,hits,seeds};}

module.exports={inverseCyclic,integralGroup,generalized,inverseDivisor};
