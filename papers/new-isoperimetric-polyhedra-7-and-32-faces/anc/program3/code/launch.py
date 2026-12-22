"""Run a single compiled checker in a detached session with a recorded PID."""
import subprocess, os, sys, resource

name = sys.argv[1]
program = sys.argv[2] if len(sys.argv)>2 else "checker"
if os.nice(0) < 10:
    os.nice(10-os.nice(0))
cap = 3000000*1024
soft,hard = resource.getrlimit(resource.RLIMIT_AS)
if soft < 0 or soft > cap:
    resource.setrlimit(resource.RLIMIT_AS,(cap,hard))
with open(name+'.log','x') as out,open(name+'.pid','x') as file:
    proc = subprocess.Popen(["./"+program]+sys.argv[3:], stdin=subprocess.DEVNULL,
                            stdout=out, stderr=subprocess.STDOUT, start_new_session=True)
    print(proc.pid,file=file)
    print('checker PID',proc.pid)
# Keep this namespace alive under launchers with per-command PID namespaces.
sys.stdout.flush()
sys.exit(proc.wait())
