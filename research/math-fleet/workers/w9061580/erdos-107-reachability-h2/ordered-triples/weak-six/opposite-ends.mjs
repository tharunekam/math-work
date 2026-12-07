function twoSidedBridge(n,weakSixSystem){
 const {ids,clauses}=weakSixSystem(n);
 const id=(tag,...p)=>{const key=tag+p.join(',');if(!ids.has(key))ids.set(key,ids.size+1);return ids.get(key)};
 for(const [name,v] of ids)if(name[0]==='w')clauses.push([-v]);
 const mark=(side,u,v)=>id(side?'leftMark':'rightMark',u,v),toMark=(side,i,j)=>side?mark(1,n-1-j,n-1-i):mark(0,i,j);
 for(let side=0;side<=1;side++){
  const o=(a,b,c)=>side?id('o',n-1-c,n-1-b,n-1-a):id('o',a,b,c);
  const quad=(s,a,c,d)=>id(side?(s?'revplus':'revminus'):(s?'u':'v'),a,c,d),m=(a,b)=>toMark(side,a,b);
  const trigger=(s,a)=>id('trigger'+side+'_'+s+'_',a);
  for(let a=0;a<n;a++)for(let t=a+1;t<n;t++)clauses.push([-m(a,t),trigger(2,a)],[-trigger(4,a),m(a,t)]);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   clauses.push([-o(a,b,c),-m(b,c),trigger(3,a)],[o(a,b,c),-trigger(3,a),m(b,c)]);
   if(side)for(let d=c+1;d<n;d++)clauses.push([-o(a,b,c),-o(b,c,d),quad(true,a,c,d)],[o(a,b,c),o(b,c,d),quad(false,a,c,d)]);
  }
  for(let a=0;a<n;a++)for(let c=a+2;c<n;c++)for(let d=c+1;d<n;d++){
   clauses.push([-quad(false,a,c,d),-trigger(2,a),m(c,d)],[-quad(true,a,c,d),-m(c,d),trigger(4,a)]);
   for(let e=d+1;e<n;e++)clauses.push([-quad(false,a,c,d),o(c,d,e),m(d,e)]);
  }
 }
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)for(let d=c+1;d<n;d++)clauses.push([-id('o',a,b,c),-id('o',b,c,d),-mark(1,a,b),-mark(0,c,d)]);
 return {ids,vars:ids.size,clauses};
}
function bridgeRow(C,w,solve,check,cap){
 const units=Array.from({length:13},(_,j)=>{const id=C.ids.get('o'+[j,j+1,j+2].join(','));return w>>j&1?id:-id});
 const r=solve(C.vars,C.clauses,units,cap,w+301);
 return [w,r.unsat??null,r.conflicts,r.decisions,r.unsat===true?check(C.vars,C.clauses,units,r.proof):r.unsat===false?r.assignment.slice(1).map(x=>x>0?'1':'0').join(''):null];
}
export {twoSidedBridge,bridgeRow};
