function audit(){
 const pop=x=>{let k=0;while(x){x&=x-1;k++}return k};
 const sides=n=>Array.from({length:1<<n},(_,x)=>x).filter(x=>pop(x)>=2);
 let checks=0, safeChecks=0,edgeSystems=0,robustFamilies=0,universalFamilies=0,noCertificate=0;
 const hallCut=(n,F)=>{for(let X=1;X<(1<<n);X++){if(F.filter(L=>L.some(s=>(s&X)===s)).length>=pop(X))return false;}return true};
 const hallSelection=(n,F)=>{const m=F.length;for(let j=1;j<(1<<m);j++){for(let t=0;t<(1<<m);t++){let u=0;for(let k=0;k<m;k++)if(j>>k&1)u|=F[k][(t>>k&1)%F[k].length];checks++;if(pop(u)<=pop(j))return false;}}return true;};
 function contract(n,F,c,e){let vs=[];for(let i=0;i<n;i++)if(e>>i&1)vs.push(i);const [x,y]=vs;const project=s=>{if(s>>y&1)s|=1<<x;return (s&((1<<y)-1))|((s>>(y+1))<<y);};return F.filter((_,i)=>i!==c).map(L=>L.map(project));}
 const pairs=s=>{let a=[];for(let x=0;x<32;x++)if(s>>x&1)for(let y=x+1;y<32;y++)if(s>>y&1)a.push((1<<x)|(1<<y));return a;};
 const moves=(n,F)=>{let m=[];F.forEach((L,c)=>{for(const e of pairs(L.reduce((a,b)=>a&b))){let G=contract(n,F,c,e);let isSafe=hallCut(n-1,G),witness=false;for(let j=1;j<(1<<F.length);j++)if(!(j>>c&1))for(let t=0;t<(1<<F.length);t++){let u=0;for(let k=0;k<F.length;k++)if(j>>k&1)u|=F[k][(t>>k&1)%F[k].length];if((u&e)===e&&pop(u)===pop(j)+1)witness=true;}safeChecks++;if(isSafe===witness)throw Error("safe criterion mismatch");if(isSafe)m.push(G);}});return m;};
 const recursive=(n,F)=>n===1||moves(n,F).some(G=>recursive(n-1,G));
 // Independently enumerate actual pairs for all permitted sides; verify every selected
 // graph by union-find (no Hall or contraction test).
 function direct(n,F){
   const opts=F.map(L=>{let a=[];for(const p of pairs(L[0]))for(const q of pairs(L[L.length-1]))a.push([p,q]);return a});
   let sel=[];
   function visit(k){if(k<opts.length){for(const o of opts[k]){sel.push(o);const r=visit(k+1);sel.pop();if(r)return true;}return false;}
      edgeSystems++;
      for(let t=0;t<(1<<F.length);t++){
        let root=Array.from({length:n},(_,i)=>i);const find=x=>{while(root[x]!==x)x=root[x];return x;};
        for(let j=0;j<F.length;j++){let e=sel[j][t>>j&1],v=[];for(let i=0;i<n;i++)if(e>>i&1)v.push(i);let x=find(v[0]),y=find(v[1]);if(x===y)return false;root[x]=y;}
        if(root.some((_,i)=>find(i)!==find(0)))return false;
      }return true;
   }return visit(0);
 }
 let familyCount=0;
 function test(n,F){familyCount++;let h=hallCut(n,F),h2=hallSelection(n,F);if(h!==h2)throw Error("Hall mismatch");if(!h)return;robustFamilies++;let r=recursive(n,F),d=direct(n,F);if(r!==d)throw Error("certificate mismatch");if(r)universalFamilies++;else noCertificate++;}
 // n=2,3,4 exhaustive unordered multisets of side-pair labels, all sides >=2.
 for(let n=2;n<=4;n++){let S=sides(n),T=[];for(let i=0;i<S.length;i++)for(let j=i;j<S.length;j++)T.push([S[i],S[j]]);let F=[];function gen(lo){if(F.length===n-1){test(n,F);return;}for(let i=lo;i<T.length;i++){F.push(T[i]);gen(i);F.pop();}}gen(0);}
 // The explicit projected example and a direct check of the lifted disjoint-side family.
 const F=[[7,14],[9,6],[11,11]];
 const example={robust:hallCut(4,F),safeMoves:moves(4,F).length,universal:direct(4,F)};
 const lift=(s,b)=>{let u=0;for(let i=0;i<4;i++)if(s>>i&1)u|=1<<(2*i+b);return u;};
 const lifted=[[3,3],[12,12],[48,48],[192,192],[lift(7,0),lift(14,1)],[lift(9,0),lift(6,1)],[lift(11,0),lift(11,0)]];
 example.liftedRobust=hallCut(8,lifted)&&hallSelection(8,lifted);
 example.liftedUniversal=direct(8,lifted);
 if(!example.robust||example.safeMoves||example.universal||!example.liftedRobust||example.liftedUniversal)throw Error("explicit example mismatch");
 return {familyCount,robustFamilies,universalFamilies,noCertificate,sideSelectionChecks:checks,safeChecks,edgeSystems,example,passed:true};
}
console.log(JSON.stringify(audit(),null,2));
