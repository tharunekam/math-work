const report={activeSets:0,weightTests:0,largeMarkedTotal:0,sixMarkExceptions:0};
const bits=m=>m.toString(2).replaceAll('0','').length,D=16;
for(let mask=0;mask<128;mask++){const active=Array.from({length:7},(_,i)=>i+1).filter(x=>mask&(1<<(x-1))),k=active.length;if(k<5||k>6)continue;
 report.activeSets++;for(let x=0;x<=D;x++)for(let y=0;y<=D;y++)for(let z=0;z<=D;z++){
 const b=[x,y,z];if(b.filter(w=>2*w>D).length>1||active.some(v=>b.reduce((v0,w,i)=>v0+((v&(1<<i))?0:w),0)>D))continue;
 report.weightTests++;if(2*(x+y+z)<=3*D)continue;report.largeMarkedTotal++;
 const j=b.findIndex(w=>2*w>D),sig=1<<j,remaining=7^sig;
 if(k===6){report.sixMarkExceptions++;throw Error("six marks above 3/2");}
 if(!active.includes(sig)||active.some(v=>bits(v)===1&&v!==sig)||[3,5,6,7].some(v=>!active.includes(v)))throw Error("unexpected exceptional support");
 const owners=active.filter(v=>!(v&sig));if(owners.length!==1||owners[0]!==remaining)throw Error("wrong heavy predecessor");
 }}
console.log(JSON.stringify(report,null,2));
