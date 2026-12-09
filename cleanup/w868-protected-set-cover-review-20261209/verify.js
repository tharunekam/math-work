// Independent regression of W868's protected set-cover suspension construction.
function verify(){
 const stats={instances:0,faces:0,deletions:0,rankChecks:0,degreeChecks:0,sizeChecks:0,fields:[2,3,5]};
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 function rank(cols,p,n){
   const basis=new Map();
   for(const col of cols){
     let v=new Uint8Array(n);for(const [i,x] of col)v[i]=(x+p)%p;
     for(let i=0;i<n;i++){let a=v[i];if(!a)continue;
       const b=basis.get(i);
       if(!b){let inv=1;while(a*inv%p!==1)inv++;for(let k=i;k<n;k++)v[k]=v[k]*inv%p;basis.set(i,v);break;}
       for(let k=i;k<n;k++)v[k]=(v[k]+p-a*b[k]%p)%p;
     }
   }
   return basis.size;
 }
 for(let r0=1;r0<8;r0++)for(let r1=1;r1<8;r1++)for(let r2=1;r2<8;r2++){
   const rows=[r0,r1,r2],classes=[],edges=[],adj=[],edgeMap=new Map(),intended=new Set();
   function vertex(c){let v=classes.length;classes.push(c);adj.push(new Set());return v;}
   function ekey(a,b){return a<b?`${a},${b}`:`${b},${a}`}
   function edge(a,b){let key=ekey(a,b);assert(classes[a]!==classes[b],"same-class edge");if(!edgeMap.has(key)){edgeMap.set(key,edges.length);edges.push([a,b]);adj[a].add(b);adj[b].add(a)}return edgeMap.get(key);}
   function tkey(a,b,c){return [a,b,c].sort((x,y)=>classes[x]-classes[y]).join(",")}
   const a=[],b=[];for(let j=0;j<3;j++){a.push(vertex(0));b.push(vertex(1));edge(a[j],b[j]);}
   let M=0,maxm=0;
   for(let mask of rows){const rim=[];for(let j=0;j<3;j++)if(mask>>j&1){rim.push(a[j],b[j],vertex(0),vertex(1));M++;}
      maxm=Math.max(maxm,rim.length/4);
      const u=vertex(2),v=vertex(2);
      for(let i=0;i<rim.length;i++){let x=rim[i],y=rim[(i+1)%rim.length];edge(x,y);edge(u,x);edge(v,x);intended.add(tkey(x,y,u));intended.add(tkey(x,y,v));}
   }
   const faces=[];
   for(let x=0;x<classes.length;x++)if(classes[x]===0)for(const y of adj[x])if(classes[y]===1)for(const z of adj[y])if(classes[z]===2&&adj[x].has(z)){
      assert(intended.delete(tkey(x,y,z)),"unintended face");
      faces.push([[edgeMap.get(ekey(y,z)),1],[edgeMap.get(ekey(x,z)),-1],[edgeMap.get(ekey(x,y)),1]]);
   }
   assert(intended.size===0,"missing faces");
   assert(classes.length===6+2*M+6&&edges.length===3+11*M&&faces.length===8*M,"size");
   stats.sizeChecks++;
   for(let j=0;j<3;j++){let d=rows.filter(m=>m>>j&1).length;assert(adj[a[j]].size===1+3*d&&adj[b[j]].size===1+3*d,"designated endpoint degree");stats.degreeChecks+=2;}
   for(let v=6;v<classes.length;v++){assert(classes[v]===2?adj[v].size<=4*maxm:adj[v].size===4,"private degree");stats.degreeChecks++;}
   stats.instances++;stats.faces+=faces.length;
   for(let d=0;d<8;d++){
      let surviving=faces.filter(col=>col.every(([i])=>i>=3||!(d>>i&1)));
      let want=rows.filter(m=>!(m&d)).length;
      for(let p of stats.fields){assert(surviving.length-rank(surviving,p,edges.length)===want,`rank ${rows} ${d} ${p}`);stats.rankChecks++;}
      stats.deletions++;
   }
 }
 return stats;
}
console.log(JSON.stringify(verify(),null,2));
