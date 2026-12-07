'use strict';
function traceHall(first,last,mode) {
 const ans={first,last,rows:[],failures:[],minRight:null,minBoth:null};
 for(let n=first;n<=last;n+=2){
  const m=x=>(x%n+n)%n,pk=(a,b,c,d)=>((a*n+b)*n+c)*n+d,un=k=>{let d=k%n;k=Math.floor(k/n);let c=k%n;k=Math.floor(k/n);let b=k%n;return [Math.floor(k/n),b,c,d];};
  function nbr(g,bi){const[a,b,c,d]=un(g),v=[pk(b,m(-a),d,m(-c)),pk(m(-b),a,m(-d),c),pk(a,m(a+b),c,m(c+d)),pk(a,m(b-a),c,m(d-c))];if(bi)v.push(pk(m(-c),m(-d),a,b),pk(c,d,m(-a),m(-b)),pk(m(a+c),m(b+d),c,d),pk(m(a-c),m(b-d),c,d));return v;}
  const one=pk(1,0,0,1),q=[one],dep=[0],tab=new Map([[one,0]]),fib=[];let D=0,checks=0;
  for(let j=0;j<q.length;j++){const g=q[j],d=dep[j];D=Math.max(D,d);if((mode==='equal'?Math.floor(g/n**3)===g%n:(Math.floor(g/n**3)+g%n)%n===0||Math.floor(g/n**3)===g%n))(fib[d]??=[]).push(g);for(const k of nbr(g,false))if(!tab.has(k)){tab.set(k,q.length);q.push(k);dep.push(d+1);}}
  for(let d=3;d<=D;d++){const X=fib[d]??[];if(!X.length)continue;checks++;for(const bi of [false,true]){const es=X.map(g=>[...new Set(nbr(g,bi).filter(v=>dep[tab.get(v)]===d-1))]),M=new Map();
    function add(i,V){for(const y of es[i])if(!V.has(y)){V.add(y);const j=M.get(y);if(j===undefined||add(j,V)){M.set(y,i);return true;}}return false;}
    let placed=0;for(let j=0;j<X.length;j++)if(add(j,new Set()))placed++;const ext=new Set(es.flat()).size;if(placed<X.length)ans.failures.push([n,d,bi?'both':'right',X.length,placed,ext]);const key=bi?'minBoth':'minRight',ratio=ext/X.length;if(!ans[key]||ratio<ans[key][0])ans[key]=[ratio,n,d,X.length,ext];
  }}ans.rows.push([n,q.length,D,checks]);
 }return ans;
}
if(require.main===module)console.log(JSON.stringify(traceHall(Number(process.argv[2]??3),Number(process.argv[3]??41),process.argv[4]??'equal')));
