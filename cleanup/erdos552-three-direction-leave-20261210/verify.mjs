function verify(){
 const assert=(v,msg)=>{if(!v)throw Error(msg)};
 const mod=(x,p)=>((x%p)+p)%p;
 const inv=(x,p)=>{for(let i=1;i<p;i++)if(mod(i*x,p)===1)return i;throw Error("inverse")};
 const prime=p=>p>=2&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(i=>p%i!==0);
 const square=(x,p)=>Array.from({length:p-1},(_,i)=>i+1).some(i=>mod(i*i,p)===mod(x,p));
 const counts={gramCases:0,gramEntries:0,directionalIncidences:0,permutationInputs:0,additiveCases:0,fixedClassSurvivors:0,swapSurvivors:0,localNormChecks:0,localNormProducts:0,arithmeticObstructions:0};
 const records=[];
 function rref(A,p,n){
   A=A.map(r=>Int32Array.from(r));let piv=[],j=0;
   for(let i=0;i<n&&j<A.length;i++){let h=j;while(h<A.length&&!A[h][i])h++;if(h===A.length)continue;
     [A[j],A[h]]=[A[h],A[j]];let z=inv(A[j][i],p);for(let c=i;c<n;c++)A[j][c]=mod(A[j][c]*z,p);
     for(let r=0;r<A.length;r++)if(r!==j&&A[r][i]){let a=A[r][i];for(let c=i;c<n;c++)A[r][c]=mod(A[r][c]-a*A[j][c],p)}
     piv.push(i);j++;
   }return {A,piv};
 }
 function det(A,p){A=A.map(r=>Int32Array.from(r));let d=1,n=A.length;for(let i=0;i<n;i++){let h=i;while(h<n&&!A[h][i])h++;if(h===n)return 0;if(h!==i){[A[h],A[i]]=[A[i],A[h]];d=mod(-d,p)}let x=A[i][i];d=mod(d*x,p);let y=inv(x,p);for(let r=i+1;r<n;r++)if(A[r][i]){let z=mod(A[r][i]*y,p);for(let c=i;c<n;c++)A[r][c]=mod(A[r][c]-z*A[i][c],p)}}return d}
 for(let q of [5,7,11,13,17]){let n=q*q;let lab=(i,x,y)=>i===0?x:mod(y+(i-1)*x,q); // x, y, x+y, ...
   for(let d of [1,2,3,Math.min(5,q+1),q+1]){
     let rows=Array.from({length:d*q},(_,i)=>Array.from({length:n},(_,v)=>+(lab(Math.floor(i/q),Math.floor(v/q),v%q)===i%q)));
     for(let i=0;i<rows.length;i++)for(let j=0;j<=i;j++){let s=0;for(let v=0;v<n;v++)s+=rows[i][v]*rows[j][v];assert(s===(i===j?q:Math.floor(i/q)===Math.floor(j/q)?0:1),"line incidence");counts.directionalIncidences++}
     for(let p of [3,5,7,11].filter(p=>p!==q)){let {A,piv}=rref(rows,p,n),free=Array.from({length:n},(_,i)=>i).filter(i=>!piv.includes(i));
       assert(piv.length===1+d*(q-1),"rank");assert(free.length===(q-1)*(q+1-d),"dimension");
       let B=free.map(i=>{let a=new Int32Array(n);a[i]=1;for(let j=0;j<piv.length;j++)a[piv[j]]=mod(-A[j][i],p);return a});
       let G=B.map((u,i)=>B.map(v=>{let s=0;for(let j=0;j<n;j++)s+=u[j]*v[j];counts.gramEntries++;return mod(s,p)}));
       let disc=det(G,p);assert(disc!==0,"nondegenerate high Gram");assert(square(disc,p)===(d%2===0||square(q,p)),"disc square class");
       counts.gramCases++;if(d===3&&(q+1)%p===0)records.push({q,p,dimension:B.length,disc,requiredSquare:square(mod((B.length/2)%2?-disc:disc,p),p)});
     }
   }
 }
 function* perms(a,i=0){if(i===a.length){yield a.slice();return}for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];yield*perms(a,i+1);[a[i],a[j]]=[a[j],a[i]]}}
 for(let q of [5,7]){
   let a=Array.from({length:q},(_,i)=>i),fix=f=>f.filter((v,i)=>v===i).length,invol=f=>f.every((v,i)=>f[v]===i);
   let all=0,swap=0;
   for(let f of perms(a))for(let g0=0;g0<q;g0++){
     counts.permutationInputs++;
     let g=a.map(x=>mod(f[x]-f[0]+g0,q)),h=a.map(x=>mod(f[x]+g0,q));
     if(!a.every(x=>a.every(y=>h[mod(x+y,q)]===mod(f[x]+g[y],q))))continue;
     counts.additiveCases++;
     if(invol(f)&&invol(g)&&invol(h)&&fix(f)+fix(g)+fix(h)===q+2)all++;
     if(f.every((v,i)=>g[v]===i)&&invol(h)&&fix(h)===q){swap++;assert(f.every((v,i)=>v===mod(i+f[0],q))&&g.every((v,i)=>v===mod(i-f[0],q)),"swap translation")}
   }
   assert(all===0&&swap===q,"trace-compatible cases");counts.fixedClassSurvivors+=all;counts.swapSurvivors+=swap;
 }
 function val(x,p){if(x===0n)return [Infinity,0n];let v=0;while(x%p===0n){x/=p;v++}return[v,x]}
 for(let pp of [3,5,7,11]){let p=BigInt(pp);
   for(let m=2;m<=90;m++){let [vm,um]=val(BigInt(m),p);if(vm%2!==1)continue;let options=[[],[]];
     for(let a=-12;a<=12;a++)for(let b=-12;b<=12;b++){if(!a&&!b)continue;let A=BigInt(a),B=BigInt(b),z=BigInt(m)*A*A-B*B;assert(z!==0n,"nonzero determinant");let [v,u]=val(z,p);let leading=vm+2*val(A,p)[0]<2*val(B,p)[0];
       let normalized=mod(Number(u%p),pp)*inv(mod(Number((leading?um:-1n)%p),pp),pp);assert(square(normalized,pp),"norm leading unit");assert(v%2===+leading,"norm valuation parity");counts.localNormChecks++;if(options[v%2].length<20)options[v%2].push([v,u]);
     }
     for(let parity of [0,1])for(let [v,u] of options[parity])for(let [w,t] of options[parity]){assert((v+w)%2===0&&square(Number((u*t)%p),pp),"two norm blocks");counts.localNormProducts++}
   }
 }
 for(let q=5;q<=20000;q+=8){let n=q+1,found=false;for(let p=3;p<=n;p+=2)if(prime(p)&&p%4===3){let [v]=val(BigInt(n),BigInt(p));if(v%2===1){assert(!square(q,p),"q nonsquare mod witness");found=true;break}}assert(found,"odd part witness");counts.arithmeticObstructions++}
 return {counts,records,allPassed:true};
}
console.log(JSON.stringify(verify(),null,2));
