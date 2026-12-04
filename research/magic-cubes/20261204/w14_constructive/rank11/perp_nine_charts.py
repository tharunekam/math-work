"""Join the split ternary local lines into reduced integral charts."""
from ast import literal_eval
from pathlib import Path
h=Path(__file__).resolve().parent
rows=[literal_eval(s[6:]) for s in (h/'perp_nine_global_local.log').read_text().splitlines() if s.startswith('LOCAL ')]
assert len(rows)==729
(h/'perp_nine_chart_data.gp').write_text('chartdata='+str(rows)+';\n')
src=(h/'perp_nine_global_local.gp').read_text().splitlines()
keep=[s for s in src if s.startswith(('val(','trans(','applyrows('))]
(h/'perp_nine_charts.gp').write_text('read("perp_nine_chart_data.gp");\n'+'\n'.join(keep)+'''
chart(k,tag,V,opts,c)={if(k>#opts,my(cc=trans(c,V));cc/=content(Pol(cc));print1(id," ",tag);for(i=1,10,print1(" ",cc[i]%2^64));print();return());my(q=opts[k][1],ls=opts[k][2]);for(j=1,#ls,chart(k+1,tag*3+j-1,applyrows(V,Mat(ls[j]),q),opts,c));};
{for(i=1,#chartdata,my(row=chartdata[i]);id=row[1];chart(1,0,matid(3),row[6],row[4]));}
quit;
''')
