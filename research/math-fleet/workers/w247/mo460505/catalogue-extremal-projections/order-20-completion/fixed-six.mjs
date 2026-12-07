import assert from 'node:assert/strict';
for(const f of [12,14]){
 const accepted=[];
 for(let a=0;a<=30;a++)for(let b=0;b<=30;b++)for(let c=0;c<=30;c++)for(let d=0;d<7;d++){
  if(f===14&&a!==0||f===12&&d%5!==2)continue;
  if(b+6*c+15*d===f*(f-1)/2 &&3*a+2*b+c===(66-f)/2)accepted.push([a,b,c,d]);
 }
 assert.deepEqual(accepted,f===12?[[7,0,6,2]]:[[0,10,6,3]]);
 console.log(JSON.stringify({fixedPoints:f,profiles:accepted}));
}
