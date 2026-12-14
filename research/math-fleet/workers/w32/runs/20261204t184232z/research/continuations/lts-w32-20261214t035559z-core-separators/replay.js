const replay = function replay(cases){
 let ncases=0,edges=0,ambient=0,allPrimitive=true;const summary=[];
 for(const c of cases){if(!c.matched)continue;ncases++;const A=[],B=[],W=c.coordinates,seen=new Set();const r1=new Set(),r2=new Set();for(let i=0;i<W.length;i++){const[a,b]=W[i];const k=a+","+b;if(seen.has(k)||a===0&&b===0)throw Error("point");seen.add(k);const u=(a+b*c.root)%c.P,v=(a+b*c.root2)%c.P;r1.add((u+c.P)%c.P);r2.add((v+c.P)%c.P);(c.colors[i]?B:A).push(W[i]);}
 if(r1.size!==W.length||r2.size!==W.length||r1.has(0)||r2.has(0)||A.length!==c.n||B.length!==c.n)throw Error("residue or balance");if(c.fraction===1&&W.length!==c.P-1)throw Error("full");
 const allowed=new Set(c.palette),actual=new Set(),all=new Set(),N=([a,b],[x,y])=>{let s=a-x,t=b-y;return s*s+t*t-s*t;};
 for(const a of A)for(const b of B){actual.add(N(a,b));edges++;}
 for(let i=0;i<W.length;i++)for(let j=0;j<i;j++){all.add(N(W[i],W[j]));ambient++;}
 if(actual.size!==allowed.size||[...actual].some(q=>!allowed.has(q))||all.size!==c.ambientLabels||all.size-actual.size!==c.ambientLabels-c.K)throw Error("labels");
 const g=(x,y)=>y?g(y,x%y):x;allPrimitive&&=[...actual].reduce(g,0)===1;summary.push({P:c.P,lower:c.lower,upper:c.upper,order:c.order,fraction:c.fraction,n:c.n,K:actual.size,rad2:c.rad2,min2:c.min2});
 }
 return {ncases,edges,ambient,allPrimitive,summary};
};
const cases=JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'));
console.log(JSON.stringify(replay(cases)));
