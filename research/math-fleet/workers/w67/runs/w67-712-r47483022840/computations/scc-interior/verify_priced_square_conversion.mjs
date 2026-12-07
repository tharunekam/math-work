function diagnoseConversion(){
 let seed=71261; const rand=(n)=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
 let graphs=0, squareCount=0, initialFaces=0, inequalities=0, actualRepairs=0, mixedGraphs=0;
 function check(m,rows,weights,w,t){
  const n=rows.length, bit=(a,i)=>(rows[a]>>i)&1, count=x=>x.toString(2).replaceAll("0","").length;
  const abb=new Set(),aab=new Set(), cycles=[];
  for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)for(let b=0;b<m;b++)for(let d=b+1;d<m;d++){
   if(bit(u,b)===bit(u,d)||bit(u,b)===bit(v,b)||bit(u,b)!==bit(v,d))continue;
   const x=[`B ${u} ${b} ${d}`,`B ${v} ${b} ${d}`,`A ${u} ${v} ${b}`,`A ${u} ${v} ${d}`];
   const face=x[rand(4)]; (face[0]==="A"?aab:abb).add(face);
   cycles.push({u,v,b,d,x});
  }
  const aw=key=>{const [,u,v]=key.split(" ").map(Number);return weights[u]*weights[v]*w};
  const bw=key=>weights[+key.split(" ")[1]]*w*w;
  let M=0; for(const x of abb)M+=bw(x);for(const x of aab)M+=aw(x);
  for(let mode=0;mode<2;mode++){
   const prices=rows.map(r=>8*840/Math.max(1,mode?m-count(r):count(r)));
   const paid=new Set(abb);
   for(const square of cycles){
    if(!aab.has(square.x[2])&&!aab.has(square.x[3]))continue;
    paid.add(prices[square.u]*weights[square.u]<=prices[square.v]*weights[square.v]?square.x[0]:square.x[1]);actualRepairs++;
   }
   for(const c of cycles)if(!paid.has(c.x[0])&&!paid.has(c.x[1]))throw Error("uncovered square");
   let pcost=0;for(const x of paid)pcost+=bw(x)*prices[+x.split(" ")[1]];
   const mass=Array.from({length:m},(_,i)=>weights.reduce((s,p,a)=>s+bit(a,i)*p*prices[a],0));
   const order=Array.from({length:m},(_,i)=>i).sort((i,j)=>mass[i]-mass[j]||i-j);
   let inv=0,min=0;for(let j=1;j<m;j++)for(let i=0;i<j;i++){
    let x=0,y=0;for(let a=0;a<n;a++){const delta=bit(a,order[i])-bit(a,order[j]);if(delta>0)x+=weights[a]*prices[a];if(delta<0)y+=weights[a]*prices[a];}
    inv+=x*w*w;min+=Math.min(x,y)*w*w;
   }
   if(inv!==min||inv>pcost||pcost>8*840*M)throw Error("priced-cover bound");
   inequalities++;
  }
  let D=0;for(let a=0;a<n;a++)D+=weights[a]*Math.max(0,t-(m-count(rows[a]))*w)**2;
  for(let i=0;i<m;i++)D+=w*Math.max(0,t-weights.reduce((s,p,a)=>s+p*bit(a,i),0))**2;
  let L=m*w+weights.reduce((x,y)=>x+y,0);if(3*D+8*M<t**3-Math.max(0,t-L)**3)throw Error("block inequality");
  graphs++;squareCount+=cycles.length;initialFaces+=abb.size+aab.size;if(abb.size&&aab.size)mixedGraphs++;
 }
 for(let u=0;u<64;u++)for(let v=0;v<64;v++)check(6,[u,v],[4,5],3,11);
 for(let m=6;m<=8;m++)for(let z=0;z<1024;z++){
  let w=1+rand(6), n=3+rand(4);
  check(m,Array.from({length:n},()=>rand(65521)%(1<<m)),Array.from({length:n},()=>w+rand(13)),w,1+rand(60));
 }
 return {graphs,mixedGraphs,squares:squareCount,initial_faces:initialFaces,priced_inequalities:inequalities,completing_square_repairs:actualRepairs,seed:71261};
}

console.log(JSON.stringify(diagnoseConversion(), null, 2));
