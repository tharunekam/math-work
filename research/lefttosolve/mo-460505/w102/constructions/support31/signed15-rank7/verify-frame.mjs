// Exact W102 finite replay; matrix transcriptions from Harada-Munemasa's length-15 maximal self-orthogonal catalogue.
const matrices = "100000012000000 010000000110000 001000000120000 000100000001100 000010000001200 000001000000011 000000100000012\n120000210210000 001020210120000 000120120210000 000001110000000 000000001110000 000000000001011 000000000000112\n102000012012000 012000021021000 000102021012000 000012012021000 000000111000000 000000000111000 000000000000112\n100000020122100 010000021012200 001000022101200 000100022210100 000010021221000 000001000000011 000000100000012\n100000001111100 010000020122100 001000021012200 000100022101200 000010022210100 000001021221000 000000100000012\n120000000002111 001020000002122 000120000001211 000001020002212 000000120001121 000000001022221 000000000121112\n102000000021110 012000000012220 000102000012201 000012000021102 000000102012021 000000012021012 000000000111000\n120000000212002 001020000220110 000120000110220 000001000210122 000000100221012 000000010222101 000000001212210\n102000000121001 012000000212002 000102000220110 000012000110220 000000100221012 000000010222101 000000001212210\n100000100011012 010000222112021 001000110100012 000100011010012 000010001101012 000001212221021 000000000000111\n100000012122221 010000010001112 001000022211221 000100011010012 000010001101012 000001000110112 000000121222121\n100000011222121 010000011122212 001000012112221 000100011211222 000010012121122 000001012212112 000000112221211";
function verify(matrices){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const tuples=n=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**(n-1-j))%3));
 const norm=v=>{let a=v.map(x=>((x%3)+3)%3), f=a.find(x=>x);return f?a.map(x=>x*f%3).join(""):null};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
 const add=(a,b,k)=>norm(a.map((x,i)=>x+k*b[i]));
 const P=tuples(7).filter(v=>v.find(x=>x)===1), Pkeys=P.map(v=>v.join(""));
 const result=[];
 for(const [i,l] of matrices.split("\n").entries()){
  const G=l.split(" ").map(s=>[...s].map(Number));
  assert(G.length===7&&G.every(v=>v.length===15),"matrix shape");
  assert(G.every(v=>G.every(w=>dot(v,w)===0)),"Gram "+i);
  const R=Array.from({length:15},(_,j)=>G.map(v=>v[j])), Rk=R.map(norm), Rset=new Set(Rk);
  const evals=P.map(v=>R.map(r=>dot(v,r)));
  assert(evals.every(v=>v.some(x=>x)),"rank "+i);
  const weights={};for(const v of evals){const w=v.filter(x=>x).length;weights[w]=(weights[w]||0)+2;}
  const E=new Map();let bad=Rset.size!==15||Rset.has(null);
  for(let j=0;j<15;j++)for(let k=j+1;k<15;k++)for(let a=1;a<=2;a++){
    let p=add(R[j],R[k],a);if(!p||Rset.has(p))bad=true;E.set(p,(E.get(p)||0)+1);
  }
  const row={code:i+1,weights,cap:!bad};
  if(!bad){
   const H=P.filter((_,j)=>evals[j].every(x=>x));
   const X=P.filter((_,j)=>!Rset.has(Pkeys[j])&&!E.has(Pkeys[j]));
   const scores=X.map(v=>H.filter(h=>dot(h,v)===0).length);
   const hist={};for(let s of scores)hist[s]=(hist[s]||0)+1;
   const Y=new Set(X.filter((_,j)=>scores[j]===4).map(v=>v.join("")));
   let tripleCount=0;
   for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++){
    const U=new Set(tuples(3).map(t=>norm(R[a].map((_,j)=>t[0]*R[a][j]+t[1]*R[b][j]+t[2]*R[c][j]))).filter(x=>x));
    assert(U.size===13,"triple rank");assert([...U].filter(v=>Rset.has(v)).length===3,"four residues in plane");
    assert([...U].every(v=>!Y.has(v)),"positive fourth in residue triple");tripleCount++;
   }
   const rel=tuples(8).filter(v=>v.find(x=>x)===1&&Array.from({length:7},(_,j)=>dot(v,H.map(h=>h[j]))).every(x=>x===0));
   assert(rel.length===1&&rel[0].every(x=>x),"free-hyperplane frame");
   const im=v=>norm(H.map((h,j)=>rel[0][j]*dot(h,v)));
   const patterns={};for(const v of Y){const z=im([...v].map(Number)).replace(/[12]/g,"1");patterns[z]=(patterns[z]||0)+1;}
   assert(Object.keys(patterns).length===56&&Object.values(patterns).every(n=>n===3),"score-four patterns");
   row.free=H.length;row.eligible=X.length;row.scoreHistogram=hist;row.top16=scores.slice().sort((a,b)=>b-a).slice(0,16).reduce((s,x)=>s+x,0);
   row.distinctResidueSecants=E.size;row.triplePlanes=tripleCount;row.frameRelation=rel[0];row.patterns=Object.keys(patterns).length;
   assert(H.length===8&&E.size===210&&row.top16===64&&Y.size===168&&tripleCount===455,"frontier result");
  }
  result.push(row);
 }
 assert(result.filter(r=>r.cap).length===1&&result[11].cap,"unique cap representative");
 return result;
}
console.log(JSON.stringify(verify(matrices),null,2));
