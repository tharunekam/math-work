function census(cap){
 const T=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)for(let k=j+1;k<7;k++)T.push((1<<i)|(1<<j)|(1<<k));
 const A=T.map(a=>T.flatMap((b,j)=>(a&b)?[]:[j]));
 if(A.some(x=>x.length!==4))throw Error("degree");
 const counts={},seen=new Set();let nodes=0;
 function dfs(R,C,NR,NC,doneR,doneC){
  if(R.size>cap||C.size>cap||[...R].some(i=>NR.has(i))||[...C].some(i=>NC.has(i)))return;
  const key=[R,C,NR,NC,doneR,doneC].map(s=>[...s].sort((a,b)=>a-b).join(",")).join("/");
  if(seen.has(key))return;seen.add(key);nodes++;
  const i=[...R].sort((a,b)=>a-b).find(i=>!doneR.has(i));
  const j=[...C].sort((a,b)=>a-b).find(j=>!doneC.has(j));
  if(i===undefined&&j===undefined){
   if(R.size!==C.size||[...R].some(i=>A[i].filter(j=>C.has(j)).length!==3)||[...C].some(j=>A[j].filter(i=>R.has(i)).length!==3))throw Error("bad leaf");
   counts[R.size]=(counts[R.size]||0)+1;return;
  }
  if(i!==undefined){for(const k of A[i])if(!C.has(k))dfs(R,new Set([...C,...A[i].filter(j=>j!==k)]),NR,new Set([...NC,k]),new Set([...doneR,i]),doneC)}
  else {for(const k of A[j])if(!R.has(k))dfs(new Set([...R,...A[j].filter(i=>i!==k)]),C,new Set([...NR,k]),NC,doneR,new Set([...doneC,j]))}
 }
 const k=A[0][0];dfs(new Set([0]),new Set(A[0].filter(j=>j!==k)),new Set(),new Set([k]),new Set([0]),new Set());
 const N=A.map(a=>a.reduce((m,j)=>m|(1n<<BigInt(j)),0n));function* bits(m){while(m){let b=m&-m;let i=0;for(let q=b;q>1n;q>>=1n)i++;yield i;m^=b}}
 const pc=m=>[...bits(m)].length;let maskNodes=0;const leaves={};
 function go(p,q,u,v){maskNodes++;let choice;while(true){if((p&u)||(q&v)||pc(p)>cap||pc(q)>cap)return;const old=[p,q,u,v];choice=null;
 for(let side=0;side<2;side++){const [a,b,z]=side?[q,p,u]:[p,q,v];for(const i of bits(a)){const nb=N[i],have=pc(nb&b),no=pc(nb&z);if(have>3||no>1)return;if(no===1){if(side)p|=nb&~z;else q|=nb&~z}else if(have===3){if(side)u|=nb&~b;else v|=nb&~b}else{const opts=nb&~b;if(!choice||pc(opts)<pc(choice.opts))choice={side,nb,opts}}}}
 if(old.every((x,i)=>x===[p,q,u,v][i]))break;
 }if(!choice){if(pc(p)!==pc(q)||[...bits(p)].some(i=>pc(N[i]&q)!==3)||[...bits(q)].some(j=>pc(N[j]&p)!==3))throw Error("bad mask leaf");leaves[pc(p)]=(leaves[pc(p)]||0)+1;return}
 const {side,nb,opts}=choice;for(const i of bits(opts)){const b=1n<<BigInt(i);if(side)go(p|(nb^b),q,u|b,v);else go(p,q|(nb^b),u,v|b)}
 }
 const missing=1n<<BigInt(k);go(1n,N[0]^missing,0n,missing);
 if(JSON.stringify(counts)!==JSON.stringify(leaves)||counts[16])throw Error("census mismatch or order16 component");
 return {cap,set_valid_states:nodes,mask_nodes:maskNodes,counts,leaves}
}
console.log(JSON.stringify(census(16)));
