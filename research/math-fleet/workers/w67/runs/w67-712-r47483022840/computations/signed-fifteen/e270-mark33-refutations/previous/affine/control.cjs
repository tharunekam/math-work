function controlData(x){
 const {data,r,h}=x,V=r.map((_,i)=>i); data.affine=true;
 data.fullTables=V.map(i=>V.map(j=>j<=i?[]:[[+r[i][j],+r[j][i],V.filter(k=>k>=1&&k<=10&&r[k][i]&&r[k][j]).length,V.filter(k=>k>=11&&r[k][i]&&r[k][j]).length,h.filter(m=>(m>>i&1)&&(m>>j&1)).length]]));
 return data;
}
module.exports=controlData;
