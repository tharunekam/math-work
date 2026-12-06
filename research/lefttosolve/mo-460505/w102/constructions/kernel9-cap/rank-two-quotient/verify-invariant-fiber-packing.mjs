const P=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);const form=([x,y])=>[x,y,(x+y)%3,(x-y+3)%3];
const choices=[];for(let mask=0;mask<512;mask++){const I=P.filter((_,i)=>mask>>i&1);if(I.length===4)choices.push(I.map(form))}
let stats={raw:0,weights:0,packing:0,active:0},hist={};
for(let major=0;major<2;major++)for(let d0=0;d0<3;d0++)for(let d1=0;d1<3;d1++)for(let d2=0;d2<3;d2++)for(let F=0;F<4;F++)for(const L of choices){
 const n=Array.from({length:4},()=>[0,0,0]);n[major][d0]++;n[major][d1]++;n[1-major][d2]++;
 const f=n.map((row,t)=>row.map((v,d)=>v+L.filter(a=>a[t]===d).length-1+(F===t)));
 stats.raw++;
 if(f.some(row=>row.some(v=>v<0))||L.some(a=>a.reduce((s,d,t)=>s+n[t][d],0)===3))continue;stats.weights++;
 for(let color=0;color<15;color++){
 const a=n.map(row=>row.slice()),b=n.map(row=>row.map(()=>0));
 for(let j=0;j<4;j++)for(let t=0;t<4;t++)(color>>j&1?a:b)[t][L[j][t]]++;
 if(a.some((row,t)=>row.some((v,d)=>v>3||b[t][d]>3||(v&&b[t][d]&&(v!==1||b[t][d]!==1)))))continue;
 stats.packing++;
 let ok=false;
 for(let om=0;om<256&&!ok;om++){
 const A=n.map(row=>row.slice()),B=n.map(row=>row.map(()=>0));for(let j=0;j<4;j++)for(let t=0;t<4;t++)if(t!==((om>>(2*j))&3))(color>>j&1?A:B)[t][L[j][t]]++;
 let valid=true;
 for(let t=0;t<4;t++){let min=0,max=0;for(let d=0;d<3;d++){
  let v=a[t][d],w=b[t][d],p=A[t][d],q=B[t][d];
  if(v&&w&&(p!==1||q!==1)){valid=false;break;}
  const m=(v&&w)?1:p+q; if(v&&w&&f[t][d]===0){valid=false;break}
  const lo=Math.max(m,+(f[t][d]>0)); const hi=v&&w?3:(m+3-Math.max(v,w));
  if(lo>hi){valid=false;break} min+=lo;max+=hi;
 }if(!valid||min>(t<2?4:2)||max<(t<2?4:2)){valid=false;break}}
 if(valid)ok=true;
 }
 if(ok){stats.active++;let k=[F,color.toString(2).replace(/0/g,"").length].join(",");hist[k]=(hist[k]||0)+1}
 }
}
if(JSON.stringify(stats)!==JSON.stringify({raw:27216,weights:7380,packing:11592,active:6264}))throw Error("unexpected census");
console.log(JSON.stringify({stats,hist}));
