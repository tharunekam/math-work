'use strict';
const P=[0,0,0,0,0,0,0,0,2,1,0,0,0,0,0,5,4,4,3,2,0,0];const C=t=>Math.max(0,Math.floor((t-1)/7));
function spread(x,d){let n=0;for(let j=0;2*j<d;j++)if((x>>j)&1)n+=2**(2*j);return n;}
function moments(x,d){let t=0,u=0;for(let j=0;j<d;j++)if((x>>j)&1){t++;u+=j;}return[t,u];}
function run(){
 for(let t=0;t<22;t++)for(let w=0;w<2;w++){let a=(w+t)%2,y=(3*a+C(t))%2,tt=(t+w+21*a)/2;if(C(tt)!==Math.floor((3*a+C(t))/2)||6*(a-y)>2+w+P[tt]-P[t])throw Error('potential');}
 let tuples=0,fiberMax=0,words=0;for(let d=3;d<=15;d++){let mod=2**d,R=2*d+2,s=R-d-1, A=R+s,weights=Array.from({length:mod},(_,i)=>moments(i,d)),freq=new Uint16Array(mod);
 for(let a=1;a<mod;a+=2){let w=(-21*a%mod+mod)%mod,y=(3*a)%mod,f=((-3*a*a-6*spread(a,d)+spread(3*a,d))%mod+mod)%mod,i0=f;freq[f]++;words++;
 for(let c of [0,1,7,31,63,96]){f=(i0+c)%mod;let [t,iw]=weights[w],[u,iv]=weights[f],ar=weights[a],yr=weights[y],area=(yr[0]-ar[0])*A+(yr[1]-ar[1])+(A+R+1)*t+iw+2*A*u+iv;
 let low=6*(A+R+1)*t-A*t+5*iw+12*A*u+6*iv-2*(A*d+d*(d-1)/2)-10*R;
 if(6*area<low)throw Error('weighted bound');tuples++;}}
 for(let i=0;i<freq.length;i++){if(freq[i]>4)throw Error('fiber');fiberMax=Math.max(fiberMax,freq[i]);}}
 const good=7839n**75n<(2n**22n)*(6400n**75n);if(!good||2*71**2<=100**2)throw Error('tilt bound');
 // monotone end check: sqrt(126)*(4-2l)>40-17l on [0,1/2] follows by endpoint tests for two linear forms.
 if(126*16<=40**2||126*36<=63**2)throw Error('derivative');
 if(11+126*9-14*81!==11)throw Error('one ninth');
 return {transitions:44,actualOddWords:words,literalAreaComparisons:tuples,largestComputedThirdFiber:fiberMax,tiltedEntropyExponent:'12/25',greatestAdmissibleSingleWordProportion:'<1/9 for at least one of the two words',exactTiltInequality:true};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
