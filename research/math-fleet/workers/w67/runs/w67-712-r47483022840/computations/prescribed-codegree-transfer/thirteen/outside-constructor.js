"use strict";
function construct(n,E,words,codegree,quota,lower){
 const tris=[],pairs=[],key=(a,b)=>Math.min(a,b)*n+Math.max(a,b);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairs.push([a,b]);for(let c=b+1;c<n;c++)tris.push([a,b,c]);}
 const pc=m=>{let s=0;for(;m;m&=m-1)s++;return s};const cx=(a,b,c)=>1<<a|1<<b|1<<c;
 let tested=0,nodes=0,flags=0;
 function solve(groups,num){
   const clauses=[];for(const g of groups){if(g.length<2)return null;clauses.push(g.map(v=>v+1),g.map(v=>-v-1));}
   function search(assign){
     nodes++;while(true){let forced=0,all=true;const score=new Int32Array(num);
       for(const C of clauses){let yes=false,open=0,unit;
         for(const l of C){const i=Math.abs(l)-1,v=assign[i];if(!v){open++;unit=l;}else if((v===1)===(l>0)){yes=true;break;}}
         if(yes)continue;if(!open)return null;all=false;
         if(open===1){assign[Math.abs(unit)-1]=unit>0?1:-1;forced++;}else for(const l of C){const i=Math.abs(l)-1;if(!assign[i])score[i]+=open===2?12:1;}}
       if(all)return assign;if(forced)continue;let best=-1,x=-1;for(let i=0;i<num;i++)if(!assign[i]&&score[i]>best){x=i;best=score[i];}for(const s of [1,-1]){const a=assign.slice();a[x]=s;const r=search(a);if(r)return r;}return null;
     }}
   const first=new Int8Array(num);first[0]=1;return search(first);
 }
 for(let index=0;index<words.length;index++){const w=words[index],edges=tris.filter((_,i)=>w[i]==="1");if(edges.length!==E)throw Error("wrong ordinary count");
   for(let z=0;z<n;z++){const mask=(1<<n)-1^(1<<z),link=edges.filter(t=>t.includes(z)).map(t=>t.filter(x=>x!==z).reduce((q,x)=>q|1<<x,0));
     for(let X=mask;X;X=(X-1)&mask){if(pc(X)!==quota||link.some(p=>(p&X)===p))continue;flags++;
       const indexvar=new Map,unique=[],both=[];for(const [i,j] of pairs){if((i===z&&(X>>j&1))||(j===z&&(X>>i&1)))both.push([i,j]);else{indexvar.set(key(i,j),unique.length);unique.push([i,j]);}}
       const groups=edges.map(([a,b,c])=>[indexvar.get(key(a,b)),indexvar.get(key(a,c)),indexvar.get(key(b,c))].filter(i=>i!==undefined));
       tested++;const colours=solve(groups,unique.length);if(!colours)continue;
       const ex=edges.map(([a,b,c])=>cx(a+2,b+2,c+2));for(let x=0;x<n;x++)if(x!==z)ex.push(cx(0,1,x+2));
       for(const [a,b] of both)for(const r of [0,1])ex.push(cx(r,a+2,b+2));
       for(let i=0;i<unique.length;i++){const [a,b]=unique[i];ex.push(cx(colours[i]===1?0:1,a+2,b+2));}
       const S=new Set(ex),out=ex.length,A=F=>S.has(F);if(out!==lower||S.size!==out)throw Error("size");
       let quad=0;for(let a=0;a<n+2;a++)for(let b=a+1;b<n+2;b++)for(let c=b+1;c<n+2;c++)for(let d=c+1;d<n+2;d++){quad++;if(A(cx(a,b,c))&&A(cx(a,b,d))&&A(cx(a,c,d))&&A(cx(b,c,d)))throw Error("tetrahedron");}
       const actual=ex.filter(t=>(t&3)===3).length;if(actual!==codegree)throw Error("wrong marked pair");
       return {E,codegree,edges:out,typesBefore:index+1,root:z,doubled:X,flags,tested,nodes,quad,word:w,words:ex.sort((a,b)=>a-b)};
     }}
 }return {E,types:words.length,flags,tested,nodes,found:false};
}
