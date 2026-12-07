'use strict';
const bit=(x,i)=>Number(x>>BigInt(i)&1n), pop=x=>{let s=0;while(x){x&=x-1n;s++;}return s;}, pow=(k)=>1n<<BigInt(k), mask=(n)=>pow(n)-1n, norm=(x,l)=>BigInt.asUintN(l,x),spread=(x,k)=>{let w=0n;for(let i=0;x;i++,x>>=1n)if(x&1n)w+=pow(k*i);return w;};
function events(x){const out=[];for(let i=0;i<=x.toString(2).length;i++){let d=bit(x,i)-(i?bit(x,i-1):0);if(d)out.push([i,-d]);}return out;}
function moment(d,ms,N){let e=[1n];for(let i of ms){e.push(0n);for(let j=e.length-1;j>0;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);}let w=1n,c=1n;for(let i=1;i<e.length;i++){c=norm(c*BigInt(d+i-1),N);w=norm(w+c*e[i],N);}return w;}

function symbolicCoefficients(){const add=(...ps)=>{let r={};for(let p of ps)for(let[k,v]of Object.entries(p))r[k]=(r[k]||0)+v;return Object.fromEntries(Object.entries(r).filter(([_,v])=>v));},times=(a,b)=>{let r={};for(let[i,u]of Object.entries(a))for(let[j,v]of Object.entries(b)){let k=[...i,...j].sort().join('');r[k]=(r[k]||0)+u*v;}return r;},scale=(p,k)=>times(p,{'':k});
 const newtons=[null,[['s',1]],[['ss',1],['b',-1]],[['sss',1],['sb',-3],['d',2]],[['ssss',1],['ssb',-6],['bb',3],['sd',8],['f',-6]],[['sssss',1],['sssb',-10],['sbb',15],['ssd',20],['bd',-20],['sf',-30],['h',24]]];
 const c=[];function cf(no,j,vars){let ans={};for(let[mon,a]of newtons[no]){let arr=[{'':a}];for(let v of mon){let ar=vars[v],tmp=Array.from({length:j+1},()=>({}));for(let i=0;i<arr.length;i++)for(let k=0;k<ar.length&&i+k<=j;k++)tmp[i+k]=add(tmp[i+k],times(arr[i],ar[k]));arr=tmp;}ans=add(ans,arr[j]);}return ans;}
 for(let j=0;j<5;j++){let t=scale(cf(j+1,0,{s:[{x:1}],b:[{a:1}],d:[{c:1}],f:[{e:1}],h:[{g:1}]}),(j+2)*(j+3)/2);for(let k=2;k<=j+1;k++)t=add(t,scale(cf(k,j-k+1,{s:c,b:[{b:1}],d:[{d:1}],f:[{f:1}],h:[{h:1}]}),-1));c.push(t);}return c;}
function run(){const co=symbolicCoefficients(),Q=[[1n,1n],[1n,1n]],pi=9765n,P=pow(60)-1n;let seed=112982;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;}const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 function evalP(p,v){let s=0n;for(let [w,c] of Object.entries(p)){let a=BigInt(c);for(let k of w)a*=v[k];s+=a;}return s;}
 let examples=0,cnt=0;
 for(let R=1;R<=45;R++)for(let k=0;k<12;k++){let M=pow(R),N=6*R,X=0n;for(let j=0;j<9;j++)X=(X<<32n)+BigInt(rnd());X=norm(X,5*R)|1n;if(k%3===0)X|=M-1n;if(k%4===0)X=norm(X,2*R);
 let T=[];for(let i=0;i<5*R;i++)if(bit(X,i))T.push(R+i);if(k===1)T.push(6*R+9);let target=moment(3,T,N),e=[1n],fac=[1n],W=1n,A=0n;
 for(let i=R;i<N;i++)if(bit(target-W,i)){A+=pow(i);cnt++;e.push(0n);fac.push(norm(fac[fac.length-1]*BigInt(fac.length),N));for(let j=e.length-1;j;j--)e[j]=norm(e[j]+(e[j-1]<<BigInt(i)),N);W=0n;for(let j=0;j<e.length;j++)W=norm(W+fac[j]*e[j],N);}
 let Y=3n*X,z=norm(Y/M-3n*X*X-6n*spread(X,2)+spread(Y,2),R),V=spread(norm(Y,R),2)+M*M*spread(z,2);let v={x:X,a:spread(X,2),b:V,c:spread(X,3),d:spread(Y,3),e:spread(X,4),f:spread(Y,4),g:spread(X,5),h:spread(Y,5)};
 let sum=0n;for(let j=0;j<5;j++)sum+=M**BigInt(j)*evalP(co[j],v);
 if(W!==target||norm(sum,5*R)!==A/M)throw Error('six-window raw Newton');examples++;}
 let all=0,minimum=60,phaseTable=[];for(let k=1n;k<pi;k++)if(k%31n){let n=pop(k*(P/pi));minimum=Math.min(n,minimum);all++;}if(minimum!==12)throw Error('spectral minimum');
 for(let r=0;r<60;r++){let M=pow(r),z=(94n*pi/7n)*M**2n-(79892n*pi/315n)*M**3n+(8696684n*pi/3255n)*M**4n;let pops=[];for(let k=0n;k<7n;k++)pops.push(pop(((-(z+pi/7n*k)*(P/pi))%P+P)%P));let m=Math.min(...pops);if(m!==[22,24,23,23][r%4])throw Error('seven phase sweep');phaseTable.push({r,min:m,pops});}
 let full=0,resChecks=0,nonintegral=0;function inv3(R){let t=1n;for(let i=1;i<R;i*=2)t=norm(t*(2n-3n*t),Math.min(2*i,R));return t;}
 for(let R=25;R<=66;R++)for(let rep=0;rep<3;rep++){let M=pow(R),x=M-1n,t=norm(BigInt(rnd())+(BigInt(rnd())<<32n),R),X=x+M*t+M**2n*norm(BigInt(rnd()),R)+M**3n*norm(BigInt(rnd()),R)+M**4n*norm(BigInt(rnd()),R),Y=3n*X;
 const es=(w,k)=>events(w).map(([i,s])=>[k*i,BigInt(s),pow(k)-1n]);let V=es(norm(Y,R),2);V.push([2*R,-196n,15n]);
 let z=norm(3n*t-10n*inv3(R),R),ref=norm(-10n*inv3(R),R);for(let j=0;j<R;j++)if(bit(z,j)!==bit(ref,j))V.push([2*R+2*j,BigInt(bit(z,j)-bit(ref,j)),1n]);
 let va={x:es(X,1),a:es(X,2),b:V,c:es(X,3),d:es(Y,3),e:es(X,4),f:es(Y,4),g:es(X,5),h:es(Y,5)},cut=5*R,atoms=new Map();
 for(let j=0;j<5;j++)for(let [w,k]of Object.entries(co[j])){if(![...w].some(k=>k!=='x'))continue;
 function go(l,p,c,d){if(p>=cut)return;if(l===w.length){if(c%d===0n)return;let u=gcd(c,d);c/=u;d/=u;if(pi%d)throw Error('new denominator '+d);
 atoms.set(p,(atoms.get(p)||0n)+(pi/d*c<<BigInt(p)));nonintegral++;return;}
 for(let[n,a,b]of va[w[l]])if(p+n<cut)go(l+1,p+n,c*a,d*b);}
 go(0,j*R,BigInt(k),1n);}
 let a=0n,ex=(94n*pi/7n)*M*M-(79892n*pi/315n)*M**3n+(8696684n*pi/3255n)*M**4n;
 for(let i=0;i<5*R;i++){a+=atoms.get(i)||0n;if(i<4*R+20)continue;if((a-ex)%(pi/7n))throw Error('full high-word phase at '+[R,i]);resChecks++;}full++;}
 return{literalSixWindowTargets:examples,ordinaryMarksDecoded:cnt,fifthRecurrence:co[4],possiblePrimitive31Residues:all,unrestrictedMinimum:minimum,fullWindowExamples:full,nonintegralPartialAtoms:nonintegral,exactFifthPhaseResidues:resChecks,sixtyBySeven:phaseTable};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
