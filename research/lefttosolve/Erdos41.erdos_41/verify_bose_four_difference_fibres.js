function fieldChart(q,degree) {
 const red=x=>(x%q+q)%q,N=q**degree-1,period=degree===3?N:N/(q-1),fac=[];
 let n=N;for(let p=2;p*p<=n;p++)if(n%p===0){fac.push(p);while(n%p===0)n/=p}if(n>1)fac.push(n);
 for(let form=1;form<q**degree;form++){let u=form;const f=Array.from({length:degree},()=>{const a=u%q;u=Math.floor(u/q);return a});if(!f[0])continue;
  function mul(x,y){const a=Array(2*degree-1).fill(0);for(let i=0;i<degree;i++)for(let j=0;j<degree;j++)a[i+j]+=x[i]*y[j];for(let k=a.length-1;k>=degree;k--){const c=red(a[k]);for(let i=0;i<degree;i++)a[k-degree+i]-=c*f[i]}return a.slice(0,degree).map(red)}
  const one=Array(degree).fill(0);one[0]=1;const z=one.slice();z[1]=1;z[0]=0;
  function power(e){let x=one,y=z;while(e){if(e%2)x=mul(x,y);e=Math.floor(e/2);if(e)y=mul(y,y)}return x}
  if(String(power(N))!==String(one)||fac.some(p=>String(power(N/p))===String(one)))continue;
  const logs=Array(q);let a=one;for(let e=0;e<N;e++){if(a[1]===1&&a.slice(2).every(a=>a===0))logs[a[0]]=e%period;const h=a.at(-1);a=f.map((t,i)=>red((i?a[i-1]:0)-h*t))}
  if(new Set(logs).size!==q)throw Error('ill-defined chart');
  return {logs,period,f};
 }throw Error('no primitive polynomial')
}
function inspect(q,degree){
 const {logs,period:v,f}=fieldChart(q,degree);if(degree===4)logs.push(0);const n=logs.length,mod=x=>(x%v+v)%v,one=new Set(),pairs=[];
 for(let a=0;a<n;a++)for(let b=0;b<n;b++){if(a!==b)one.add(mod(logs[a]-logs[b]));if(a<b)pairs.push([a,b,mod(logs[a]+logs[b])])}
 if(one.size!==n*(n-1))throw Error('not Sidon');const hist=new Uint16Array(v),degreeHist=new Uint8Array(v*n);let maxDegree=0,missing=[],min=n,max=0,classes=0,extras=0;
 for(const [a,b,s] of pairs)for(const [c,d,t] of pairs){if(a===c||a===d||b===c||b===d)continue;const diff=mod(s-t);hist[diff]++;
 for(const i of [a,b,c,d]){const val=++degreeHist[i*v+diff];maxDegree=Math.max(maxDegree,val);if(val>2)throw Error('support-degree bound')}}
 const R=q*q+q+1;for(let d=1;d<v;d++){if(one.has(d)||degree===3&&d%R===0){if(hist[d])throw Error('the singleton or scalar class has proper rows');continue;}
 classes++;const h=hist[d];if(!h)missing.push(d);min=Math.min(min,h);max=Math.max(max,h);if(degree===3&&4*h<q-5*Math.sqrt(q)-16)throw Error('Weil bound');
 if(!h&&d%(q+1)&&d%((q*q+1)/2))extras++;}
 return {q,degree,polynomial:[...f,1],classes,singletons:one.size,min,max,maxDegree,zero_fibres:missing.length,unclassified_missing:extras,sample:missing.slice(0,20)};
}
if(typeof module!=='undefined'){module.exports={fieldChart,inspect};if(require.main===module){const qs=process.argv.slice(2).map(Number);console.log(JSON.stringify((qs.length?qs:[5,7,11,13,17,19,23,29,31,37,41,43]).map(q=>inspect(q,3)),null,2))}}
