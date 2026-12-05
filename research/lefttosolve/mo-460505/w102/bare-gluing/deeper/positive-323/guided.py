"""Check conditional plane intersections before expanding any linked vector host prefix."""
import ctypes
import importlib.util
from itertools import product
import json
import os
from pathlib import Path
import subprocess
import sys

WIDE='43632892ae860022331c6357198d9d4972ce89c4'


class Geometry:
    def __init__(self,engine,source,checker,tmp):
        self.E,self.source,self.tmp=engine,source,tmp
        self.binary=checker
        self.lib=ctypes.CDLL(str(checker))
        wide=tmp/'pinned-wide'
        self.E['git']('archive','--output='+str(tmp/'wide.tar'),WIDE+':'+self.E['WORKER']+'/bare-gluing/deeper')
        wide.mkdir();subprocess.run(['tar','-xf',str(tmp/'wide.tar'),'-C',str(wide)],check=True)
        sys.path.insert(0,str(wide))
        import advance
        self.wide=advance
        spec=importlib.util.spec_from_file_location('w102_geometry_driver',source/'screen-one-bose-orbit.py')
        self.driver=importlib.util.module_from_spec(spec);spec.loader.exec_module(self.driver)
        self.model=self.driver.make_base(323)
        self.bare=advance.source_table(source,323)
        self.base=tmp/'geometry-model.json'
        self.base.write_bytes(self.E['canonical'](self.model))
        self.issued=0
        self.readtip=self.E['fresh_tip']()
        self.scope=self.E['SCOPE']
        self.cached=set(self.E['git']('ls-tree','-r','--name-only',self.readtip,'--',self.scope+'/pruned',self.scope+'/geometry').stdout.decode().splitlines())

    def second_children(self,first):
        tools,opts=self.driver.options_after(self.base,first)
        i=min(opts,key=lambda j:(len(opts[j]),j))
        self.E['check'](i==13 and 4*len(opts[i])==3420,'Unexpected compulsory second orbit')
        for j,(_,_,_,v,a) in enumerate(sorted(opts[i],key=lambda x:(x[3],x[4]))):
            for sa,sv in product((0,1),repeat=2):
                yield 4*j+2*sa+sv+1,first+[{'orbit':i,'vertex_a':list(tools['PG'][a]),'vertex_v':list(tools['PG'][v]),'signs':[sa,sv]}]

    def stored(self,path):
        git=self.E['git']
        if path not in self.cached:return None
        return json.loads(git('show',self.readtip+':'+path).stdout)

    def assess(self,hosts,case):
        E=self.E;key=E['ident'](hosts)
        D=self.bare
        for h in hosts:D=self.wide.direct_table(D,self.model['long_orbit_seeds'][h['orbit']],h)
        E['check'](218<=len(D)<=2*(109+10*len(hosts)) and len(D)%2==0,'Invalid signed-direction union')
        published=self.stored(self.scope+'/pruned/'+key+'.json')
        geompath=self.scope+'/geometry/'+key+'.json'
        stored=published or self.stored(geompath)
        if stored is not None:
            E['check'](stored['source_commit']==E['SOURCE'] and stored['wide_commit']==WIDE and
                stored['sample']==323 and stored['prefix_sha256']==key and stored['input_hosts']==hosts and
                stored['ambient_completion_proved'] is False,'Restored geometry mismatch')
            if stored['status']=='EXCLUDED':
                E['check'](self.wide.replay(D,stored['certificate'])==stored['obstruction'],'Invalid restored proof')
                return False
            if stored['status']=='GLOBAL_NECESSITY_FAILED':
                table=(ctypes.c_short*2187)(*(D.get(i,-1) for i in range(2187)))
                stage,status,detail=self.driver.check(self.lib,table)
                E['check'](stage==stored['global_stage'] and status==stored['global_status'] and bool(status)
                            and detail==stored['global_necessary_checks'],'Invalid global necessity')
                return False
            E['check'](stored['status']=='UNRESOLVED' and stored['global_status']==0 and
                stored['global_stage']=='survived' and stored['independent_local_replay']['vector_hosts']==len(hosts),
                'Saved survivor lacks reconstructive replay')
            return True
        try:
            result=self.wide.bare_screen(323,D,self.tmp)
        except subprocess.CalledProcessError as err:
            if err.returncode not in (-9,137):raise
            result={'status':'UNRESOLVED','reason':'Geometry process exhausted its memory allocation before classification'}
        doc={'sample':323,'source_commit':E['SOURCE'],'wide_commit':WIDE,'first_host_case_id':3,
             'second_host_case_id':case,'case_indices_one_based':True,'depth':len(hosts),'input_hosts':hosts,
             'prefix_sha256':key,'ambient_completion_proved':False,**result}
        if result['status']=='UNRESOLVED':
            values=[D.get(i,-1) for i in range(2187)]
            stage,status,detail=self.driver.check(self.lib,(ctypes.c_short*2187)(*values))
            doc.update(global_stage=stage,global_status=status,global_necessary_checks=detail)
            if status:doc['status']='GLOBAL_NECESSITY_FAILED'
            else:
                rebuilt,receipt=self.driver.reconstructed_table(self.tmp,self.binary,self.base,hosts)
                E['check'](values==rebuilt and receipt['vector_hosts']==len(hosts),'Independent table mismatch')
                doc['independent_local_replay']=receipt
        c=E['publish_files']({geompath:E['canonical'](doc)+b'\n'},
            'mo-460505: test conditional geometry at sample 323 depth '+str(len(hosts))+' '+key[:14],self.tmp)
        self.issued+=1
        print('PUBLISHED GEOMETRY',c,'depth',len(hosts),'second case',case,doc['status'],flush=True)
        return doc['status']=='UNRESOLVED'
