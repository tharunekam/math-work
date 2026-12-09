import {readFileSync} from "node:fs";
function verify(rows,residuals) {
  function req(x,msg){if(!x)throw Error(msg)}
  function choose(n,k){if(k>n)return 0n;let x=1n;k=Math.min(k,n-k);for(let j=1;j<=k;j++){const num=x*BigInt(n-j+1);req(num%BigInt(j)===0n,"choose exactness");x=num/BigInt(j)}return x}
  const ceildiv=(a,b)=>Math.floor((a+b-1)/b);
  const sqrts=(n)=>{let q=0;while(q*q<n)q++;return q};
  const red17=(a,b)=>[1,2,4,8,9,13,15,16].includes((b-a+17)%17);
  const red5=(a,b)=>[1,4].includes((b-a+5)%5);
  let stat={rows:0,targets:0,original:{single:0,field:0,random:0},factorTests:0,primeTests:0,probabilityChecks:0,base17Quadruples:0,base5Triples:0,baseSymmetryChecks:0,gridReplacements:0,lexReplacements:0,minLexThreshold:Infinity,maxLexClass:0,maxGridOrder:0};
  for(const [n,k,red,countKey] of [[17,4,red17,"base17Quadruples"],[5,3,red5,"base5Triples"]]){
    for(let a=0;a<n;a++)for(let b=0;b<n;b++){req(red(a,b)===red(b,a),"symmetry");stat.baseSymmetryChecks++}
    function visit(start,x){if(x.length===k){let colors=new Set();for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)colors.add(red(x[i],x[j]));req(colors.size===2,"monochrome base");stat[countKey]++;return}for(let a=start;a<=n-k+x.length;a++)visit(a+1,[...x,a])}
    visit(0,[]);
  }
  req(rows.length===837&&residuals.length===837,"row count");
  const seen=new Set(),targets=new Set(), replacements=[];
  for(let i=0;i<rows.length;i++){
    const row=rows[i];req(row.length===7&&row.every(Number.isSafeInteger),"row type");
    const [m,c,h,a,b,r,q]=row;
    req(residuals[i].length===2&&residuals[i][0]===m&&residuals[i][1]===c,"residual alignment");
    const key=m+","+c;req(!seen.has(key),"duplicate");seen.add(key);targets.add(m);
    const L=m-h-r,t=ceildiv(L,a);
    req(14303<=m&&m<=64879&&m<c&&h>=1&&h<=4&&a>=2&&b>=2&&r>=1,"parameter bounds");
    req(c===h+a*b+r&&Math.max(a,b)<L&&L<=a*b&&2<=t&&t<=b,"total/threshold");
    // Paired divisor scan, not the source's full first-class loop.
    for(let d=1;d*d<=L;d++){stat.factorTests++;if(L%d===0){let e=L/d;req(!(d<=a&&e<=b)&&!(e<=a&&d<=b),"forbidden product")}}
    if(q===0){req(r===1,"single");stat.original.single++}
    else if(q>0){req(q>=2&&q<t&&q<b&&b<=q*q&&r<=q+1,"field bounds");for(let d=2;d*d<=q;d++){stat.primeTests++;req(q%d!==0,"prime")}stat.original.field++}
    else {
      req(q===-1&&r>=2,"random tag");let E=BigInt(t*(t-1)/2);
      req(choose(b,t)*BigInt(r)*(BigInt(r)-1n)**E<BigInt(r)**E,"random bound");
      stat.probabilityChecks++;stat.original.random++;
      // For r=2 or 3 there are no non-unit slope differences.
      let Q=sqrts(b);
      if((r===2||r===3)&&Q>=2&&Q<t){
        req(b<=Q*Q&&(Q-1)*(Q-1)<b,"grid capacity");
        stat.gridReplacements++;stat.maxGridOrder=Math.max(stat.maxGridOrder,Q);
        replacements.push({m,c,h,a,b,r,t,mode:"grid",q:Q});
      }else{
        req(r===2&&b<=17*5*5*5&&t>3*2*2*2,"lex capacity");
        stat.lexReplacements++;stat.minLexThreshold=Math.min(stat.minLexThreshold,t);stat.maxLexClass=Math.max(stat.maxLexClass,b);
        replacements.push({m,c,h,a,b,r,t,mode:"lex",orders:[17,5,5,5],maxMissingColor:24});
      }
    }
    stat.rows++;
  }
  stat.targets=targets.size;
  req(stat.original.single===14&&stat.original.field===730&&stat.original.random===93,"original modes");
  req(stat.gridReplacements+stat.lexReplacements===93,"replacement coverage");
  return {stat,replacements};
}
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
console.log(JSON.stringify(verify(read("original-witnesses.json"),read("original-residuals.json")),null,2));
