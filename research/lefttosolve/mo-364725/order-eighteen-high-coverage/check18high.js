function check(){
 const comb=(n,k)=>{let a=[];function rec(s,i){if(s.length===k){a.push(s);return}for(let j=i;j<n;j++)rec([...s,j],j+1)}rec([],0);return a};
 const assert=(b)=>{if(!b)throw Error("implication failed")};
 const pairs=s=>s.flatMap((x,i)=>s.slice(i+1).map(y=>[x,y]));
 const set=a=>new Set(a); const inter=(a,b)=>[...a].filter(x=>b.has(x)).length;
 const union=(a,b)=>set([...a,...b]);
 const rows=comb(6,3).flatMap(T=>comb(4,2).map(E=>({T,E,
 co:set(pairs(T).map(p=>p.join(",")+";"+E.join(","))),
 row:set(pairs(T).flatMap(p=>E.map(x=>p.join(",")+";"+x))),
 end:set(T.flatMap(i=>E.map(x=>i+";"+x)))})));
 let profiles=[], counts={"B5":0,"B6q0":0,"B6q1":0,"B6q3":0,"B6q0end11":0};
 for(let c=12;c<=14;c++)for(let l=0;l<=14;l++)for(let t=0;t<=14;t++)
 for(let A=0;A<=9;A++)for(let B=0;B<=9;B++)for(let e=16;e<=28;e++){
 if(c+l+t!==14||A+B!==9||e>2*c||e+2*A>2*c+2*l||B>3*t)continue;
 assert(c===12&&l===0&&t===2&&(B===5||B===6));if(B===5)assert(e===16);profiles.push({c,l,t,A,B,e});
 }
 let examined=0;
 for(let i=0;i<rows.length;i++)for(let j=0;j<rows.length;j++){if(i===j)continue;examined++;
 let x=rows[i],y=rows[j], b=union(x.co,y.co).size,q=inter(x.row,y.row),v=union(x.end,y.end).size,
 it=inter(set(x.T),set(y.T)),ie=inter(set(x.E),set(y.E));
 assert(q===it*(it-1)/2*ie);assert(v===12-it*ie);
 if(b===5){counts.B5++;assert(it===2&&ie===2&&v===8)}
 else{assert(b===6);assert(q===0||q===1||q===3);counts["B6q"+q]++;
 if(q===3)assert(it===3&&ie===1);
 if(q===1)assert(it===2&&ie===1&&v===10);
 if(q===0&&v===11){counts.B6q0end11++;assert(it===1&&ie===1)}
 }
 }
 return {profiles,examined,counts,failures:0};
}
console.log(JSON.stringify(check(),null,2));
