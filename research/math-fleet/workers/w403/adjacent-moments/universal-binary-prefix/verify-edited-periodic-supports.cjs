'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
function circle(x){let [n,d]=x,states=new Map(),bits=[];while(!states.has(n)){states.set(n,bits.length);let c=n&1n;bits.push(Number(c));n=(n-c*d)/2n;}let p=states.get(n),pre=bits.slice(0,p),body=bits.slice(p);return {pre,body,ones:body.reduce((a,b)=>a+b,0),len:body.length};}
function Sigma(x){const {pre,body}=circle(x),poly=a=>a.reduceRight((x,b)=>4n*x+BigInt(b),0n);return add(Q(poly(pre)),Q(4n**BigInt(pre.length)*poly(body),1n-4n**BigInt(body.length)));}
function F(x){return add(add(mul(Q(-3n),mul(x,x)),mul(Q(-6n),Sigma(x))),Sigma(mul(Q(3n),x)));}
function inv(a,t){let z=1n;for(let l=1;l<t;l*=2)z=BigInt.asUintN(Math.min(t,2*l),z*(2n-a*z));return z;}
function power(x,t){return BigInt.asUintN(t,x[0]*inv(x[1],t));}
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}

function perturb(){let examples=0,damagedBits=0,anchoredPhases=0,prefixTests=0,settledTests=0,truncations=0,maxH=0,minDamage=Infinity,maxDamage=0;
 let seed=20261207;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 for(let r=2;r<=9;r++){const X=2n**BigInt(r)-1n,B=X*(X+2n);
 for(let a=1n;a<=X;a+=2n){const J=X/gcd(X,3n*a*a);if(J<3n)continue;
 const q=Q(-a,X),q3=mul(Q(3n),q),f=F(q);for(let ex=0;ex<4;ex++){let m=10+(rand()%72),es=new Set();
 let want=1+rand()%Math.min(m-2,12);while(es.size<want)es.add(1+rand()%(m-1));
 let E=[...es].sort((a,b)=>a-b),base=power(q,m),H=0n,signs=E.map(b=>1n-2n*((base>>BigInt(b))&1n));
 for(let i=0;i<E.length;i++)H+=signs[i]*2n**BigInt(E[i]); const qh=add(q,Q(H)),qh3=mul(Q(3n),qh),fh=F(qh),p=m+r+16;
 let yd=power(q3,p)^power(qh3,p),D=[];for(let pos=0;pos<p;pos++)if((yd>>BigInt(pos))&1n){if(!E.some(b=>pos>=b&&pos<b+r+4))throw Error('carry escaped');D.push(pos);}
 if(q3[0]-q3[1]*power(q3,p)!==qh3[0]-qh3[1]*power(qh3,p))throw Error('unsettled tail');
 const nodes=[];for(let i=0;i<E.length;i++){nodes.push([E[i],mul(Q(-6n*signs[i]),q)]);for(let j=i;j<E.length;j++)nodes.push([E[i]+E[j],Q(i===j?-3n-6n*signs[i]:-6n*signs[i]*signs[j])]);}
 const y0=power(q3,p);for(let t of D)nodes.push([2*t,Q(1n-2n*((y0>>BigInt(t))&1n))]);
 nodes.sort((a,b)=>a[0]-b[0]);const starts=[...new Set([0,...nodes.map(x=>x[0])])].sort((a,b)=>a-b);let val=f,totalK=1+(r+5)*E.length+E.length*(E.length+1)/2;
 let all=nodes.reduce((a,[u,c])=>add(a,mul(Q(2n**BigInt(u)),c)),f);if(all[0]!==fh[0]||all[1]!==fh[1])throw Error('literal rational mismatch');
 let partial=f,idx=0;for(let k=0;k<starts.length;k++){const b=starts[k];while(idx<nodes.length&&nodes[idx][0]===b){partial=add(partial,mul(Q(2n**BigInt(b)),nodes[idx][1]));idx++;}
 let [num,den]=partial;if(den/gcd(den,B)!==J||(B*B)%den||den>B*X)throw Error('partial denominator');
 let T=b+5*r+8+Math.ceil(Math.log2(1+nodes.filter(t=>t[0]<=b).reduce((v,[u,c])=>v+Number(c[0]<0n?-c[0]:c[0])/Number(c[1])*2**(u-b),0)));
 let coeff=(num-den*power(partial,T))/(2n**BigInt(T));if(!(coeff<0n&&coeff>-den))throw Error('transient');
 let next=k+1<starts.length?starts[k+1]:2*p+17;if(power(partial,next)!==power(fh,next))throw Error('prefix');anchoredPhases++;prefixTests++;settledTests++;}
 for(let cap of [m,m+1,m+11]){let raw=power(qh,cap);if(power(F(Q(raw)),cap)!==power(fh,cap))throw Error('finite F');truncations++;}
 examples++;damagedBits+=D.length;maxH=Math.max(maxH,E.length);maxDamage=Math.max(maxDamage,D.length);
 }}
 }return {periods:[2,9],examples,damagedBits,anchoredPhases,prefixTests,settledTests,truncations,maxFlips:maxH,maxOutputDamage:maxDamage};}

function integerBase(){let cases=0,cells=0,nearTests=0,idealChecks=0,rawExtensions=0,rawMaskTests=0;let seed=1937;const rem=(x,d)=>(x%d+d)%d;
 function step(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed>>>0;}
 for(let ex=0;ex<700;ex++){let m=6+step()%80,q=ex%2?Q(-1n,3n):Q(-1n),R=m+step()%19,w0=power(q,m),E=[],aux=1n;
 for(let i=1;i<m;i++)if(step()%11===0)E.push(i);let H=0n,ss=E.map(i=>1n-2n*((w0>>BigInt(i))&1n));
 E.forEach((b,i)=>{H+=ss[i]<<BigInt(b);});let qh=add(q,Q(H)),trueY=mul(Q(3n),qh),f=F(qh),M=2n**BigInt(R),remote=step()%29;
 let Fz=add(f,Q(3n*BigInt(remote)));let prev=0n,partialH=0n,defined=new Map(),ys=[];
 let base=add(mul(Q(-3n),mul(q,q)),mul(Q(-6n),Sigma(q))),terms=[];
 for(let k=0;k<E.length;k++){let b=E[k];terms.push([b,mul(mul(Q(-6n),q),Q(ss[k]))]);for(let i=k;i<E.length;i++){terms.push([E[k]+E[i],Q(k===i?-3n-6n*ss[k]:-6n*ss[k]*ss[i])]);}}
 for(let w=remote,pos=0;w;w>>=1,pos++)if(w&1)terms.push([pos,Q(3n)]);
 for(let i=0;i<m+12;i++){if(E.includes(i))partialH+=ss[E.indexOf(i)]<<BigInt(i);let numer=mul(Q(3n),add(q,Q(partialH)))[0],Y=numer<0n?1n:0n,actual=(trueY[0]>>BigInt(i))&1n;ys.push(Y);if(i===0||Y!==prev){terms.push([2*i,Q(prev-Y,3n)]);defined.set(2*i,Y);}
 if(actual!==Y){if(i>4&&!E.some(b=>0<=i-b&&i-b<=4))throw Error('integer carry escaped');terms.push([2*i,Q(actual-Y)]);nearTests++;}prev=Y;}
 const raw=terms.reduce((v,[t,c])=>add(v,mul(Q(2n**BigInt(t)),c)),base);
 if(raw[0]!==Fz[0]||raw[1]!==Fz[1])throw Error('integer phase polynomial');
 for(let i=0;i<m;i++){let z=terms.filter(([t])=>t<=i).reduce((v,[t,c])=>add(v,mul(Q(2n**BigInt(t)),c)),base),
 target=q[1]===3n?Q(1n-5n*ys[Math.floor(i/2)],15n):Q(-16n,3n);
 if(rem(z[0]*target[1]-target[0]*z[1],z[1]*target[1])!==0n)throw Error('phase class');cells++;
 }
 if(q[1]===3n){let sum=0n,rr=BigInt(R);for(let i=0;i<m;i++){let j=BigInt(i);sum+=4n*rr+j+4n*(rr+j)*ys[i]-(4n*rr+2n*j)*ys[Math.floor(i/2)];}
 if(sum*2n<4n*rr*BigInt(m)-rr)throw Error('ideal area');idealChecks++;}
 cases++;}
 function W(d,s,N){let e=[1n];for(let j of s){let v=2n**BigInt(j);e.push(0n);for(let i=e.length-1;i;i--)e[i]=BigInt.asUintN(N,e[i]+v*e[i-1]);}let sum=1n,fact=1n;for(let i=1;i<e.length;i++){fact=BigInt.asUintN(N,fact*BigInt(d+i-1));sum=BigInt.asUintN(N,sum+fact*e[i]);}return sum;}
 for(let R=4;R<=30;R++)for(let j=0;j<8;j++){const m=1+step()%R,N=3*R,M=2n**BigInt(R);let x=BigInt.asUintN(m,BigInt(step()))|1n,tail=BigInt.asUintN(R,BigInt(step())),T=[];for(let z=0;z<R;z++){if((x>>BigInt(z))&1n)T.push(R+z);if((tail>>BigInt(z))&1n)T.push(2*R+z);}
 if(j&1)T.push(4*R+(step()%9));let target=W(3,T,N),S=[],sw=0n;
 for(let i=R;i<N;i++){if(((target-W(1,S,N))>>BigInt(i))&1n){S.push(i);sw|=2n**BigInt(i);}}
 if(target!==W(1,S,N)||((sw>>BigInt(R))&(M-1n))!==(3n*x%M))throw Error('literal first word');
 if(sw>>BigInt(2*R)!==power(add(F(Q(x)),Q(3n*x/M+3n*tail)),R))throw Error('literal wide third word');rawExtensions++;rawMaskTests+=S.length;}
 return{integerPhaseCases:cases,partialResidues:cells,carryCorrections:nearTests,alternatingAreaTests:idealChecks,literalRemoteMasks:rawExtensions,ordinaryMarksDecoded:rawMaskTests};}
function basis(r){let X=(1n<<BigInt(r))-1n, Y=X+2n,B=X*Y;
 let step=1n,k=X/gcd(X,3n);for(let p=3n;p*p<=k;p+=2n){let t=0;while(k%p===0n){k/=p;t++;}if(t)step*=p**BigInt((t+1)>>1);}step*=k;
 const list=[]; const pos=(x,d)=>((x%d)+d)%d;
 const cost=(r,z,m=new Map())=>{if(z===0n)return 0;if(!r)return 1000;const key=[r,z].join('/');if(m.has(key))return m.get(key); let v=z%2n===0n?cost(r-1,z/2n,m):1+Math.min(cost(r-1,(z-1n)/2n,m),cost(r-1,(z+1n)/2n,m));m.set(key,v);return v;};
 for(let a=step;a<=X;a+=2n*step){const q=Q(-a,X),y=mul(Q(3n),q),f=F(q),s=pos(-(B/f[1])*f[0],Y),sraw=pos(-(B/f[1])*f[0],B),L=mul(Q(6n),q)[1],mod=B/L,sbase=sraw%mod;let smin=2*r;for(let j=0n;j<L;j++)smin=Math.min(smin,pc(sbase+j*mod));
 let rem=1n+pos(3n*a-1n,X),delta=pc(rem)-pc(a),C2=2*smin+2*delta+Math.min(0,smin+2*delta);
 list.push({r,a:a.toString(),linearDen:y[1].toString(),s:s.toString(),L:L.toString(),minThird:smin,delta,credit:C2,den:2*r});}
 return list;}

function firstWieferich(limit){const sieve=new Uint8Array(limit+1);let checked=0;for(let p=2;p<=limit;p++)if(!sieve[p]){for(let j=p*p;j<=limit;j+=p)sieve[j]=1;if(p===2)continue;checked++;let e=p-1,a=2n,v=1n,mod=BigInt(p)**2n;while(e){if(e&1)v=(v*a)%mod;e>>=1;a=(a*a)%mod;}if(v===1n)return {first:p,oddPrimesChecked:checked};}return{};}
function allPeriods100(){const records={"12959":["7",[["2",1],["11",1],["19",1],["31",1]]],"27953":["3",[["2",4],["1747",1]]],"221951":["7",[["2",1],["5",2],["23",1],["193",1]]],"1425527":["5",[["2",1],["383",1],["1861",1]]],"3415403":["2",[["2",1],["17",2],["19",1],["311",1]]],"19628971":["2",[["2",1],["3",1],["5",1],["73",1],["8963",1]]],"224968241":["6",[["2",4],["5",1],["7",1],["31",1],["12959",1]]],"2598660833":["3",[["2",5],["47",1],["709",1],["2437",1]]],"2931542417":["3",[["2",4],["11",1],["1913",1],["8707",1]]],"2812085643403":["3",[["2",1],["3",3],["7",1],["379",1],["19628971",1]]],"11248342573613":["2",[["2",2],["2812085643403",1]]],"57912614113275649087721":["6",[["2",3],["5",1],["83",1],["383",1],["4049",1],["11248342573613",1]]],"9520972806333758431":["15",[["2",1],["3",1],["5",1],["17",1],["257",1],["27953",1],["2598660833",1]]],"45845313252060947":["2",[["2",1],["13",1],["5573",1],["221951",1],["1425527",1]]],"618970019642690137449562111":["3",[["2",1],["3",1],["5",1],["17",1],["23",1],["89",1],["353",1],["397",1],["683",1],["2113",1],["2931542417",1]]],"6113571371":["2",[["2",1],["5",1],["179",1],["3415403",1]]],"13753593975618284111":["11",[["2",1],["5",1],["224968241",1],["6113571371",1]]],"13842607235828485645766393":["3",[["2",3],["97",1],["1297",1],["13753593975618284111",1]]]},pairs={"147573952589676412927":["193707721","761838257287"],"21514198099633918969":["2298041","9361973132609"],"224958284260258499201":["202029703","1113491139767"],"1414788616326148885598999113":["2147483647","658812288653553079"],"12761021422289693921":["420778751","30327152671"],"19343993777516776559493121":["4363953127297","4432676798593"]},cap=2000000,primes=[],flags=new Uint8Array(cap+1);for(let p=2;p<=cap;p++)if(!flags[p]){primes.push(p);for(let j=p*p;j<=cap;j+=p)flags[j]=1;}
 const modpow=(b,e,N)=>{let a=1n;while(e){if(e&1n)a=a*b%N;b=b*b%N;e>>=1n;}return a;},done=new Set();
 function primeCert(p){if(p<2n)throw Error('nonprime');if(p<=BigInt(cap)){if(flags[Number(p)])throw Error('small composite');return;}if(done.has(p))return;let [w,fs]=records[p]||[];if(!w)throw Error('missing prime '+p);w=BigInt(w);let n=1n;for(let [q,e] of fs){q=BigInt(q);primeCert(q);n*=q**BigInt(e);if(gcd(p,modpow(w,(p-1n)/q,p)-1n)!==1n)throw Error('order');}if(n!==p-1n||modpow(w,n,p)!==1n)throw Error('Lucas certificate');done.add(p);}
 const sqrt=n=>{let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y;}},reps=new Set();let divisions=0,splits=0;
 function sweep(N){let n=N;for(let v of primes){let p=BigInt(v);if(p*p*p>n)break;divisions++;let e=0;while(n%p===0n){n/=p;e++;}if(e>=2)reps.add(String(p));}if(n<=BigInt(cap)**3n){if(n>1n){let u=sqrt(n);if(u*u===n)reps.add(String(u));}return;}
 if(records[n]){primeCert(n);return;}if(!pairs[n])throw Error('missing split '+n);let[a,b]=pairs[n].map(BigInt);if(a*b!==n||gcd(a,b)!==1n)throw Error('noncoprime split');splits++;sweep(a);sweep(b);}
 for(let r=1;r<=100;r++)sweep(2n**BigInt(r)-1n);let all=[...reps].sort((a,b)=>Number(a)-Number(b));for(let v of all){let p=BigInt(v);if(p>=5n&&modpow(2n,p-1n,p*p)===1n)throw Error('Wieferich exception');}
 return {originalPeriods:100,cubicTrialCutoff:cap,trialDivisions:divisions,exactCoprimeSplits:splits,certifiedLargePrimes:done.size,possibleRepeatedPrimes:all};}

function run(){const allPeriods=allPeriods100();const wieferich=firstWieferich(1093);if(wieferich.first!==1093)throw Error('finite prime calculation');const units=Array.from({length:36},(_,i)=>basis(i+1)).flat(),special=units.filter(z=>z.linearDen!=='1');if(units.length!==69||special.length!==15||special.some(z=>20*z.credit<13*z.den))throw Error('unit phase certificate');return {periodRecurrenceCertificates:allPeriods,smallPrimeCheck:wieferich,perturbations:perturb(),integerAndRemote:integerBase(),unitLiftMasks:units.length,nonintegralLinearUnitMasks:special.length,unitPhaseTable:special};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
