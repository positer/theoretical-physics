# Run in an empty target directory. Only dependency closure of the two tasks, not all Mathlib.
# LEAN_HOME must designate the official v4.36.0 binary distribution.
import subprocess,pathlib,os,json
root=pathlib.Path(__file__).resolve().parent
dl=pathlib.Path("downloads").resolve();dl.mkdir(exist_ok=True)
rows=(root/"lock/cache-keys.tsv").read_text().splitlines()
files=[];lines=[]
for r in rows:
 m,k=r.split(); h=f"{int(k):016x}"
 f=dl/(h+".ltar");files.append(str(f))
 lines += ['url = "https://cache.mathlib.org/mathlib4-master/f/'+h+'.ltar"', 'output = "'+str(f)+'"']
c=dl/"curl.conf";c.write_text("\n".join(lines)+"\n")
subprocess.run(["curl","--fail","--retry","2","--parallel","--parallel-max","32","--silent","--show-error","--config",str(c)],check=True)
subprocess.run([os.environ["LEAN_HOME"]+"/bin/leantar","-x","-j","-"],input=json.dumps(files).encode(),check=True)
