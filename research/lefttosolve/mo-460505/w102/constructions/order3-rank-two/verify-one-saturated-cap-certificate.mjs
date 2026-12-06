// Exact integer certificate for a complete one-saturated cap. No LP or external dependencies.
const cap=[81,243,729,1053,1,10,262,973,982,1234,29,776,1045,1027,307,1010,299,1252,794,757,803,289,3,30,786,1218,1245,1005,255,321,795,996,807,309,264,48,1290,750,1263,1257,980,1052,44,1039,260,274,1043,301,1241,1222,1285,52,770,1249,995,772,1229,761,1139,1184,862,968,349,142,970,383,1393,1426,1331,1147,472,1070,1358,1381,1417,854,96,393,1209,1311,879,366,1320,1131,132,1389,930,1347,330,384,1434,816,870,114,137,928,1361,1109,398,937,460,1343,1450,839,955,478,406,415,335,812,830,1307];
const normals=[4,5,250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402];
function verify(cap,normals) {
 const N=2187,V=Array.from({length:N},(_,n)=>Array.from({length:7},(_,i)=>Math.floor(n/3**(6-i))%3)),enc=a=>a.reduce((n,x)=>3*n+(x%3+3)%3,0),canon=n=>Math.min(n,enc(V[n].map(x=>-x))),S=new Set(cap),covered=new Set(),g=n=>{const [a,b,c,d,e,f,h]=V[n];return canon(enc([a+d,b+e,c,d+f,e+h,f,h]))},dot=(a,b)=>V[a].reduce((s,x,i)=>s+x*V[b][i],0)%3;
 function assert(x,msg){if(!x)throw Error(msg);}
 assert(S.size===112 && cap.every(x=>x>0&&canon(x)===x&&S.has(g(x))&&g(g(g(x)))===x),"size or symmetry");
 for(let i=0;i<cap.length;i++)for(let j=0;j<i;j++)for(let s of [-1,1]){let z=canon(enc(V[cap[i]].map((x,k)=>x+s*V[cap[j]][k])));assert(z&&!S.has(z),"cap");covered.add(z);}
 assert(covered.size===981,"complete cap");
 const m=normals.map((_,i)=>i<2?1:3),cnt=m.reduce((s,x)=>s+x,0),counts=cap.map(x=>[x,g(x),g(g(x))].reduce((sum,y)=>sum+normals.reduce((r,a,i)=>r+(dot(a,y)===0?m[i]:0),0),0));
 assert(counts.every(n=>n===33)&&24*3*cnt>108*33,"certificate");
 const sectionCounts=[];for(let x=0;x<3;x++)for(let y=0;y<3;y++)sectionCounts.push(cap.filter(p=>(V[p][2]-x*V[p][5]-y*V[p][6])%3===0).length);
 assert(sectionCounts.filter(n=>n===56).length===1,"single saturation");
 const hist={};for(let n of counts)hist[n]=(hist[n]||0)+1;
 return {points:S.size,covered:covered.size,sectionCounts,normalMultiplicity:3*cnt,coefficientHistogram:hist,lower:24*3*cnt,upper:108*Math.max(...counts)};
}
console.log(JSON.stringify(verify(cap,normals)));
