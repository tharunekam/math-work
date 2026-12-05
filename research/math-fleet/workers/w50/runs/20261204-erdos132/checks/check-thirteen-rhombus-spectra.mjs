import {readFileSync} from 'node:fs';

function lengthSystem(records) {
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){const t=a%b;a=b;b=t;}return a;}
  function normalize(row){let g=row.reduce(gcd,0n);if(g===0n)return row;if(row.find(x=>x!==0n)<0n)g=-g;return row.map(x=>x/g);}
  // Bareiss's exact fraction-free determinant. All row swaps are recorded in the sign.
  function determinant(matrix){
    if(!matrix.length)return 1n;
    const a=matrix.map(r=>r.slice());let previous=1n,sign=1n;
    for(let k=0;k<a.length-1;k++){
      let p=k;while(p<a.length&&a[p][k]===0n)p++;
      if(p===a.length)return 0n;
      if(p!==k){[a[p],a[k]]=[a[k],a[p]];sign=-sign;}
      const pivot=a[k][k];
      for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){
        const top=a[i][j]*pivot-a[i][k]*a[k][j];
        if(top%previous!==0n)throw Error("nonexact Bareiss division");
        a[i][j]=top/previous;
      }
      previous=pivot;
    }
    return sign*a.at(-1).at(-1);
  }
  const result=[];
  for(const r of records){
    const id=Number(r[0]);let packed=BigInt(r[4]);
    const col=Array.from({length:13},()=>Array(13).fill(-1));let palette=0;
    for(let a=0;a<13;a++)for(let b=a+1;b<13;b++){
      const c=Number(packed&7n);packed>>=3n;col[a][b]=col[b][a]=c;palette=Math.max(palette,c+1);
    }
    const echelon=Array(palette).fill(null),selected=[],derivations=[];
    let total=0,rhombi=0;
    for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=0;c<13;c++)for(let d=c+1;d<13;d++){
      if(c<=a||b===c||b===d)continue;
      if(col[a][c]!==col[b][c]||col[a][c]!==col[a][d]||col[a][c]!==col[b][d])continue;
      rhombi++;
      for(let x=1;x<13;x++){
        const row=Array(palette).fill(0n);
        for(const [v,sign] of [[a,1n],[b,1n],[c,-1n],[d,-1n]]){
          if(v!==x)row[col[v][x]]+=sign;
          if(v!==0)row[col[v][0]]-=sign;
        }
        total++;
        let reduced=normalize(row);
        for(let j=0;j<palette;j++){
          if(reduced[j]===0n)continue;
          if(echelon[j]){
            const pivot=echelon[j],leading=pivot[j],factor=reduced[j];
            reduced=normalize(reduced.map((value,k)=>leading*value-factor*pivot[k]));
          }else{
            echelon[j]=reduced;selected.push(row);derivations.push([a,b,c,d,x]);break;
          }
        }
      }
    }
    const record={id,rare:Number(r[3]),palette,rhombi,constraints:total,nullity:palette-selected.length,derivations};
    if(selected.length===palette-1){
      const cofactors=Array.from({length:palette},(_,c)=>{
        const m=selected.map(row=>row.filter((_,j)=>j!==c));return (c%2?-1n:1n)*determinant(m);
      });
      const ratios=normalize(cofactors);
      if(ratios.some(q=>q<=0n))throw Error("not positive "+id);
      if(selected.some(row=>row.reduce((s,v,i)=>s+v*ratios[i],0n)!==0n))throw Error("invalid minor "+id);
      record.ratios=ratios.map(String);
      record.nonzeroMinor=String(cofactors[0]);
    }
    result.push(record);
  }
  return result;
}

const root=new URL('../receipts/thirteen-word-orbits/',import.meta.url);
const reps=readFileSync(new URL('representatives.tsv',root),'utf8').trimEnd().split(/\r?\n/).slice(1).map(l=>l.split('\t'));
const certificates=lengthSystem(reps);
const lines=['orbit\tpalette\trare\trhombi\tnullity\tprimitive_squared_lengths\tfirst_cofactor\tindependent_rhombus_rows'];
for(const r of certificates)lines.push([r.id,r.palette,r.rare,r.rhombi,r.nullity,r.ratios?.join(',')??'',r.nonzeroMinor??'',r.derivations.map(q=>q.join(',')).join(';')].join('\t'));
const stored=readFileSync(new URL('projective-squared-spectra.tsv',root),'utf8');
if(stored!==lines.join('\n')+'\n')throw Error('Incorrect integer row certificate');
const extremal=certificates.filter(r=>r.rare===3);
for(const r of extremal){
  const expected=r.palette===6?'1,3,4,7,9,12':'1,3,4,7,9,12,13';
  if(r.ratios.map(Number).sort((a,b)=>a-b).join(',')!==expected)throw Error('Unexpected extremal spectrum');
}
console.log(JSON.stringify({classes:certificates.length,determined:certificates.filter(r=>r.nullity===1).length,extremal_classes:extremal.length,extremal_determined:extremal.filter(r=>r.nullity===1).length,failures:0},null,2));
