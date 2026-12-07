function witness(){
 const mul=(p,k)=>p.map(t=>k*t),d=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
 const R=65,B0=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)
 if(x*x+y*y===R*R&&!(x===-60&&y===-25))B0.push([13*x,13*y]);
 const half=p=>p[1]>0||(p[1]===0&&p[0]>0)?0:1;
 B0.sort((p,q)=>half(p)-half(q)||-Math.sign(p[0]*q[1]-p[1]*q[0]));
 const p=mul([49,38],13),q=mul([95,10],13),P=[-925,-530],Q=[-435,-30];
 const B=B0,A=[...B,p,q,P,Q],L=[...new Set(A.flatMap(z=>A.map(t=>d(z,t))))].sort((a,b)=>a-b);
 const ranks=new Map(L.map((v,i)=>[v,i])),W=L.length;
 const i=0,j=B.findIndex(z=>z[0]===-65*13&&z[1]===0);
 const collect=(x,y,k)=>[k,k+1,k+2].map(z=>[d(B[z],x),d(B[z],y)]);
 const first=collect(p,q,i),second=collect(P,Q,j);
 if(JSON.stringify(first)!==JSON.stringify(second))throw Error('double realization');
 const [a,b,c]=first.map(v=>v.map(d=>ranks.get(d)));
 const jumps=[b[0]-a[0],b[1]-a[1],c[0]-b[0],c[1]-b[1]];
 const norms=[p,q,P,Q].map(z=>d(z,[0,0]));
 if(new Set(norms).size!==4||j<=2||B.length<24)throw Error('orbit or consecutive triple');
 return {integerScale:13,firstObservers:[p,q],secondObservers:[P,Q],radiusSquared:(65*13)**2,
 coreCount:B.length,sites:A.length,firstThree:[B[i],B[i+1],B[i+2]],secondThree:[B[j],B[j+1],B[j+2]],
 squaredObserverNorms:norms,sixSquaredSpokes:first,labelsIncludingZero:W,rankJumps:jumps,
 shortThresholdNumerator:16*W,shortCostNumerator:B.length*jumps.reduce((t,x)=>t+Math.abs(x),0)};
}
console.log(JSON.stringify(witness(),null,2));
